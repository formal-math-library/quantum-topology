import Canon.Lemmas.ComplementaryLemmas.InftyCat.RetractSegal
import Canon.Lemmas.FurtherTheory.FusionLoops.Segal.NFold
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.SuspensionSegal

/-!
# The suspension of an n-fold Segal space

The levels `(a, k)` of the suspension of an n-uple simplicial space `Z`, for a fixed first index
`a`, are the disjoint union, over the monotone maps from `a` to `⦋1⦌`, of a point for each constant
map and of `Z_k` for each other one. If `Z` has an object, this n-uple simplicial space is a retract
of the product of `Z` with a discrete set, so it is an n-fold Segal space when `Z` is one; if `Z` is
empty, it is discrete. Hence the suspension is an (n+1)-fold Segal space.

## Main results

* `ComplementaryLemmas.InftyCat.isNFoldSegal_suspension_obj`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace FurtherTheory.FusionLoops.HigherCat

namespace ComplementaryLemmas.InftyCat

variable {n : ℕ} (Z : NUpleSimplicialSpace.{u} n) (a : SimplexCategory)

/-- The n-uple simplicial space of the levels `(a, k)` of the suspension of `Z`. -/
abbrev suspensionRow : NUpleSimplicialSpace.{u} n := atFirstIndex (suspension.obj Z) a

/-- The constant diagram on the set of monotone maps from `a` to `⦋1⦌`. -/
abbrev mapsToOne : NUpleSimplicialSpace.{u} n :=
  (Functor.const _).obj (discrete.obj (ULift.{u} (a ⟶ ⦋1⦌)))

/-- The map to `⦋1⦌` of a simplex of the suspension. -/
def suspensionRowFst : suspensionRow Z a ⟶ mapsToOne a where
  app k :=
    { app := fun j => ↾(fun p : SuspensionSimplex Z ((frontIndex a).obj k.unop) j => p.1.1)
      naturality := fun _ _ _ => rfl }
  naturality k l f := by
    ext j p
    exact ULift.ext _ _ (Category.id_comp p.1.1.down)

/-- The maps between the levels `(a, k)` do not change the map to `⦋1⦌` of a simplex. -/
theorem suspensionRow_map_fst {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l)
    {j : SimplexCategoryᵒᵖ} (p : SuspensionSimplex Z ((frontIndex a).obj k.unop) j) :
    (SuspensionSimplex.mapIndex ((frontIndex a).map f.unop) p).1.1.down = p.1.1.down :=
  Category.id_comp p.1.1.down

/-- The maps between the levels `(a, k)` move the simplex of `Z`. -/
theorem suspensionRow_map_snd {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l)
    {j : SimplexCategoryᵒᵖ} (p : SuspensionSimplex Z ((frontIndex a).obj k.unop) j) :
    (SuspensionSimplex.mapIndex ((frontIndex a).map f.unop) p).1.2 =
      p.1.2.map ((Z.map f).app j) := by
  obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
  have e : (frontIndex a).map f.unop 0 ≫ c = c := Category.id_comp c
  show (if IsConstantMap ((frontIndex a).map f.unop 0 ≫ c) then none else _) = _
  rw [e]
  split_ifs with h
  · rw [hp.2 h]
    rfl
  · rfl

/-- The simplex of `Z` of a simplex of the suspension, for an object `x` of `Z`: the degenerate
images of `x` for the identity arrows of the objects. -/
def suspensionRowSnd (x : Z.Obj) : suspensionRow Z a ⟶ Z where
  app k := suspensionLevelRetract Z ((frontIndex a).obj k.unop)
    ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x)
  naturality k l f := by
    ext j p
    refine (congrArg (fun o => Option.getD o _) (suspensionRow_map_snd Z a f p)).trans ?_
    obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    cases z with
    | none =>
      have h : (toZero k.unop).op ≫ f = (toZero l.unop).op :=
        congrArg Quiver.Hom.op (hom_zeroIndex_ext (f.unop ≫ toZero k.unop) (toZero l.unop))
      show (Z.obj l).map _ ((Z.map (toZero l.unop).op).app (op ⦋0⦌) x) =
        (Z.map f).app j ((Z.obj k).map _ ((Z.map (toZero k.unop).op).app (op ⦋0⦌) x))
      rw [← h, Z.map_comp]
      exact (NatTrans.naturality_apply (Z.map f) _ _).symm
    | some z' => rfl

/-- The simplices of the suspension over pairs of a map to `⦋1⦌` and a simplex of `Z`, which is
forgotten when the map is constant. -/
def toSuspensionRow : mapsToOne a ⊗ Z ⟶ suspensionRow Z a where
  app k :=
    { app := fun j => ↾(fun p : ULift.{u} (a ⟶ ⦋1⦌) × (Z.obj k).obj j =>
        (⟨(p.1, if IsConstantMap p.1.down then none else some p.2), by
          by_cases h : IsConstantMap p.1.down
          · exact iff_of_true (if_pos h) h
          · exact iff_of_false (fun e => Option.some_ne_none _ ((if_neg h).symm.trans e)) h⟩ :
            SuspensionSimplex Z ((frontIndex a).obj k.unop) j))
      naturality := fun j j' θ => by
        ext p
        refine SuspensionSimplex.ext rfl ?_
        show (if IsConstantMap p.1.down then none else some ((Z.obj k).map θ p.2)) =
          (if IsConstantMap p.1.down then none else some p.2).map ((Z.obj k).map θ)
        split_ifs <;> rfl }
  naturality k l f := by
    ext j p
    refine SuspensionSimplex.ext (Category.id_comp _).symm ?_
    refine Eq.trans ?_ (suspensionRow_map_snd Z a f _).symm
    show (if IsConstantMap p.1.down then none else some ((Z.map f).app j p.2)) =
      (if IsConstantMap p.1.down then none else some p.2).map ((Z.map f).app j)
    split_ifs <;> rfl

/-- If `Z` has an object, the levels `(a, k)` of its suspension are a retract of the product of `Z`
with the discrete set of maps to `⦋1⦌`. -/
noncomputable def suspensionRowRetract (x : Z.Obj) :
    Retract (suspensionRow Z a) (mapsToOne a ⊗ Z) where
  i := lift (suspensionRowFst Z a) (suspensionRowSnd Z a x)
  r := toSuspensionRow Z a
  retract := by
    ext k j p
    obtain ⟨⟨⟨c⟩, z⟩, hp⟩ := p
    refine SuspensionSimplex.ext rfl ?_
    show (if IsConstantMap c then none else some (Option.getD z _)) = z
    split_ifs with h
    · exact (hp.2 h).symm
    · cases z with
      | none => exact absurd (hp.1 rfl) h
      | some z => rfl

/-- When the maps to `⦋1⦌` of all simplices of the levels `(a, k)` are constant, the maps between
these levels are isomorphisms. -/
theorem isIso_suspensionRow_map (h : ∀ (k : Fin n → SimplexCategory) (j : SimplexCategoryᵒᵖ)
    (p : SuspensionSimplex Z ((frontIndex a).obj k) j), IsConstantMap p.1.1.down)
    {k l : (Fin n → SimplexCategory)ᵒᵖ} (f : k ⟶ l) : IsIso ((suspensionRow Z a).map f) := by
  have : ∀ j, IsIso (((suspensionRow Z a).map f).app j) := fun j => by
    refine (isIso_iff_bijective _).2 ⟨fun p q e => ?_, fun q => ?_⟩
    · have hc := congrArg
        (fun t : SuspensionSimplex Z ((frontIndex a).obj l.unop) j => t.1.1.down) e
      exact SuspensionSimplex.ext_of_isConstantMap
        (((suspensionRow_map_fst Z a f p).symm.trans hc).trans (suspensionRow_map_fst Z a f q))
        (h _ _ _)
    · let q' : SuspensionSimplex Z ((frontIndex a).obj l.unop) j := q
      refine ⟨(⟨(q'.1.1, none), iff_of_true rfl (h _ _ q')⟩ :
        SuspensionSimplex Z ((frontIndex a).obj k.unop) j), ?_⟩
      exact SuspensionSimplex.ext_of_isConstantMap (suspensionRow_map_fst Z a f _) (h _ _ _)
  exact NatIso.isIso_of_isIso_app _

/-- The levels `(a, k)` of the suspension of an n-fold Segal space form an n-fold Segal space. -/
theorem isNFoldSegal_suspensionRow (hK : ∀ k, SSet.KanComplex (Z.obj k)) (hZ : IsNFoldSegal Z) :
    IsNFoldSegal (suspensionRow Z a) := by
  by_cases hx : Nonempty Z.Obj
  · obtain ⟨x⟩ := hx
    exact isNFoldSegal_of_retract (suspensionRowRetract Z a x)
      (isNFoldSegal_tensor (isNFoldSegal_const _) hZ)
  · have : SSet.KanComplex ((suspensionRow Z a).obj (op (zeroIndex n))) := by
      have := hK (op (restIndex ((frontIndex a).obj (zeroIndex n))))
      exact kanComplex_suspensionLevel Z ((frontIndex a).obj (zeroIndex n))
    refine isNFoldSegal_of_isIso fun k => isIso_suspensionRow_map Z a (fun k j p => ?_) _
    let v : zeroIndex n ⟶ k := fun i => SimplexCategory.const ⦋0⦌ (k i) 0
    exact p.2.1 (Option.eq_none_iff_forall_ne_some.2 fun z _ => hx ⟨(Z.map v.op).app (op ⦋0⦌)
      ((Z.obj (op k)).map (SimplexCategory.const ⦋0⦌ j.unop 0).op z)⟩)

/-- The suspension of an n-fold Segal space of Kan complexes is an (n+1)-fold Segal space. -/
theorem isNFoldSegal_suspension_obj (hK : ∀ k, SSet.KanComplex (Z.obj k)) (hZ : IsNFoldSegal Z) :
    IsNFoldSegal (suspension.obj Z) := by
  refine (isNFoldSegal_succ_iff _).2 ⟨fun k => ?_, fun a => isNFoldSegal_suspensionRow Z a hK hZ,
    fun k => ?_⟩
  · have := hK (op fun i => k i.succ)
    have h := isSegalSpace_suspension_curry_comp_evaluation Z (op fun i => k i.succ)
    have e : (consAt n (k 0)).obj (fun i => k i.succ) = k := funext (Fin.cases rfl fun _ => rfl)
    rwa [curry_comp_evaluation (suspension.obj Z) _ (k 0), e] at h
  · have := isIso_suspensionRow_map Z ⦋0⦌ (fun _ _ _ => rfl) (toZero k).op
    exact isWeakEquivalence_of_isIso _

end ComplementaryLemmas.InftyCat
