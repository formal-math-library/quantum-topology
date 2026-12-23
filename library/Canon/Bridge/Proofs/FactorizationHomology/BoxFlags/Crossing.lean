import Canon.Bridge.Proofs.FactorizationHomology.BoxFlags.ChainForest
import Canon.Lemmas.InfinityCat.CoherentChains
import Canon.Lemmas.InfinityCat.CoherentRetract
import Canon.Lemmas.InfinityCat.LittleCubesOperad
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OpenCoverNerve

/-!
# Simplices of little cubes across the levels of a chain

A chain of tuples of boxes over a monotone family of levels, with a simplex of assignments that
carry every member, gives a simplex of the infinity-operad of little cubes.  On a path of vertices
each level is crossed in one step, with the assignment at the vertex where this step starts, and
along a chain of paths with the affine combinations of these vertices: any assignment that agrees
at each level with one that carries a tuple carries it.

## Main definitions

* `InfinityCat.CubeFam.toSSetObjEquiv_sComp`: composition of singular simplices is pointwise.
* `FactorizationHomology.ChainLevels.Crossing`: the data.
* `FactorizationHomology.ChainLevels.Crossing.toSimplex`: the simplex of little cubes.

## Main results

* `FactorizationHomology.ChainLevels.Crossing.toSimplex_comap`: it is natural.
* `FactorizationHomology.ChainLevels.Crossing.toSimplex_of_const`: for a constant simplex of
  assignments it is the simplex of a chain of morphisms.
* `FactorizationHomology.ChainLevels.Crossing.proj_toSimplex`: it lies over the chain.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory Set InfinityCat CoherentNerve

noncomputable section

namespace InfinityCat.CubeFam

variable {n : ℕ}

/-- Composition of singular simplices of morphisms of little cubes is pointwise. -/
theorem toSSetObjEquiv_sComp {a b c : CubeFam n} {d : SimplexCategoryᵒᵖ}
    (p : (SimplicialCategory.sHom a b).obj d) (q : (SimplicialCategory.sHom b c).obj d)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (a ⟶ c)) d (CoherentNerve.sComp p q) t =
      TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d p t ≫
        TopCat.toSSetObjEquiv (TopCat.of (b ⟶ c)) d q t := by
  have hc : SimplicialCategory.sHomComp a b c =
      Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)) ≫
        TopCat.toSSet.map (eComp TopCat a b c) := rfl
  set w' := (Functor.LaxMonoidal.μ TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c))).app d
    (p, q) with hw
  have h1 : (TopCat.toSSet.map (CartesianMonoidalCategory.fst (TopCat.of (a ⟶ b))
      (TopCat.of (b ⟶ c)))).app d w' = p :=
    congrArg (fun φ => φ.app d (p, q))
      (Functor.Monoidal.μ_fst TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)))
  have h2 : (TopCat.toSSet.map (CartesianMonoidalCategory.snd (TopCat.of (a ⟶ b))
      (TopCat.of (b ⟶ c)))).app d w' = q :=
    congrArg (fun φ => φ.app d (p, q))
      (Functor.Monoidal.μ_snd TopCat.toSSet (TopCat.of (a ⟶ b)) (TopCat.of (b ⟶ c)))
  change TopCat.toSSetObjEquiv (TopCat.of (a ⟶ c)) d
    ((SimplicialCategory.sHomComp a b c).app d (p, q)) t = _
  rw [hc]
  change (eComp TopCat a b c) (TopCat.toSSetObjEquiv _ d w' t) = _
  rw [← h1, ← h2]
  rfl

/-- The morphisms of a constant simplex are constant. -/
theorem toSSetObjEquiv_constSimplex {a b : CubeFam n} (f : a ⟶ b) (d : SimplexCategoryᵒᵖ)
    (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d (CoherentNerve.constSimplex f d) t = f := by
  unfold CoherentNerve.constSimplex
  rw [homEquiv'_eq]
  rfl

/-- The simplicial map of the singular simplices of morphisms is precomposition. -/
theorem toSSetObjEquiv_map {a b : CubeFam n} {d d' : SimplexCategoryᵒᵖ} (g : d ⟶ d')
    (p : (SimplicialCategory.sHom a b).obj d) (t : stdSimplex ℝ (Fin (d'.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d' ((SimplicialCategory.sHom a b).map g p) t =
      TopCat.toSSetObjEquiv (TopCat.of (a ⟶ b)) d p (stdSimplex.map g.unop t) := by
  rfl

end InfinityCat.CubeFam

namespace FactorizationHomology

variable {n k : ℕ} {x : ComposableArrows FinPtd.{0} k}

/-- An assignment that agrees on each level with one that carries a tuple carries it. -/
theorem carries_of_levels {z : ChainIndex x → RnBox n} {A : ChainIndex x → BoxMap n}
    (h : ∀ r : Fin (k + 1), ∃ A' : ChainIndex x → BoxMap n,
      (chainForest x).Carries z A' ∧ ∀ p : ChainIndex x, p.1 = r → A p = A' p) :
    (chainForest x).Carries z A := by
  refine ⟨fun p q hpq => ?_, fun p p' hs hne => ?_⟩
  · obtain ⟨A', hA', he⟩ := h p.1
    rw [he p rfl]
    exact hA'.le p q hpq
  · obtain ⟨A', hA', he⟩ := h p.1
    obtain ⟨q, hq, hq'⟩ := hs
    obtain ⟨h₁, -⟩ := chainParent_eq_some x hq
    obtain ⟨h₂, -⟩ := chainParent_eq_some x hq'
    rw [he p rfl, he p' (Fin.ext (by omega))]
    exact hA'.disjoint p p' ⟨q, hq, hq'⟩ hne

namespace ChainLevels

variable (n x) in
/-- Levels, tuples of boxes and a simplex of assignments that carry all of them. -/
structure Crossing (l : ℕ) where
  /-- The levels. -/
  level : Fin (l + 1) →o Fin (k + 1)
  /-- The tuples. -/
  tuple : Fin (l + 1) →o BoxForest.Tuples n (ChainIndex x)
  /-- The assignments. -/
  assign : C(stdSimplex ℝ (Fin (l + 1)), BoxForest.maps n (ChainIndex x))
  /-- Every assignment carries every tuple. -/
  carries : ∀ i t, (chainForest x).Carries (tuple i) (assign t)

namespace Crossing

variable {l : ℕ} (S : Crossing n x l)

/-- The restriction along a monotone map. -/
def comap {l' : ℕ} (ψ : Fin (l' + 1) →o Fin (l + 1)) : Crossing n x l' where
  level := S.level.comp ψ
  tuple := S.tuple.comp ψ
  assign := S.assign.comp ⟨stdSimplex.map ψ, stdSimplex.continuous_map _⟩
  carries i _ := S.carries (ψ i) _

open scoped Classical in
/-- The last vertex of a set that is at most at a level, the first if there is none. -/
def lastBelow (I : Set (ULift.{0} (Fin (l + 1)))) (q : Fin (k + 1)) : Fin (l + 1) :=
  (Finset.univ.filter fun j : Fin (l + 1) =>
    (⟨j⟩ : ULift _) ∈ I ∧ S.level j ≤ q).sup id

open scoped Classical in
theorem le_lastBelow {I : Set (ULift.{0} (Fin (l + 1)))} {q : Fin (k + 1)} {j : Fin (l + 1)}
    (hj : (⟨j⟩ : ULift _) ∈ I) (hq : S.level j ≤ q) : j ≤ S.lastBelow I q :=
  Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hq⟩)

open scoped Classical in
theorem lastBelow_le {I : Set (ULift.{0} (Fin (l + 1)))} {q : Fin (k + 1)} {c : Fin (l + 1)}
    (h : ∀ j : Fin (l + 1), (⟨j⟩ : ULift _) ∈ I → S.level j ≤ q → j ≤ c) :
    S.lastBelow I q ≤ c :=
  Finset.sup_le fun j hj => h j (Finset.mem_filter.1 hj).2.1 (Finset.mem_filter.1 hj).2.2

open scoped Classical in
theorem lastBelow_mem {I : Set (ULift.{0} (Fin (l + 1)))} {q : Fin (k + 1)} {j : Fin (l + 1)}
    (hj : (⟨j⟩ : ULift _) ∈ I) (hq : S.level j ≤ q) :
    (⟨S.lastBelow I q⟩ : ULift _) ∈ I ∧ S.level (S.lastBelow I q) ≤ q := by
  obtain ⟨c, hc, hc'⟩ := Finset.exists_mem_eq_sup (Finset.univ.filter fun j : Fin (l + 1) =>
    (⟨j⟩ : ULift _) ∈ I ∧ S.level j ≤ q)
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, hq⟩⟩ id
  have e : S.lastBelow I q = c := by
    rw [lastBelow]
    exact hc'
  rw [e]
  exact (Finset.mem_filter.1 hc).2

/-- The crossing time at a level along a chain of paths. -/
def crossTimes {a b : ULift.{0} (Fin (l + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (q : Fin (k + 1)) (e : Fin (d.unop.len + 1)) : Fin (l + 1) :=
  S.lastBelow (s.obj e).I q

/-- The assignment that has at each level the value at given times. -/
def mixed {d : ℕ} (f : Fin (k + 1) → Fin (d + 1) → Fin (l + 1))
    (u : stdSimplex ℝ (Fin (d + 1))) : ChainIndex x → BoxMap n :=
  fun p => S.assign (stdSimplex.map (f p.1) u) p

theorem continuous_mixed {d : ℕ} (f : Fin (k + 1) → Fin (d + 1) → Fin (l + 1)) :
    Continuous (S.mixed f) :=
  continuous_pi fun p =>
    (continuous_apply p).comp (S.assign.continuous.comp (stdSimplex.continuous_map _))

theorem carries_mixed {d : ℕ} (f : Fin (k + 1) → Fin (d + 1) → Fin (l + 1))
    (u : stdSimplex ℝ (Fin (d + 1))) (i : Fin (l + 1)) :
    (chainForest x).Carries (S.tuple i) (S.mixed f u) :=
  carries_of_levels fun r => ⟨S.assign (stdSimplex.map (f r) u), S.carries i _,
    fun p hp => by rw [← hp]; rfl⟩

/-- The object at a vertex. -/
def obj (j : ULift.{0} (Fin (l + 1))) : CubeFam n :=
  (x.obj (S.level j.down)).card

theorem le_of_chain {a b : ULift.{0} (Fin (l + 1))} {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : a.down ≤ b.down :=
  (SimplicialThickening.Path.le (i := a) (j := b) (s.obj 0) :)

/-- The morphism at a point of a chain of paths. -/
def value (a b : ULift.{0} (Fin (l + 1))) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (u : stdSimplex ℝ (Fin (d.unop.len + 1))) : S.obj a ⟶ S.obj b :=
  crossHom (S.carries_mixed (S.crossTimes s) u a.down) (S.tuple.monotone (le_of_chain s))
    (S.level.monotone (le_of_chain s))

theorem continuous_value (a b : ULift.{0} (Fin (l + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) : Continuous (S.value a b s) :=
  continuous_crossHom (S.continuous_mixed _) (fun u => S.carries_mixed _ u a.down) _ _

/-- The simplex of morphisms on a chain of paths. -/
def simplexApp (a b : ULift.{0} (Fin (l + 1))) (d : SimplexCategoryᵒᵖ)
    (s : (Chains a b).obj d) : (SimplicialCategory.sHom (S.obj a) (S.obj b)).obj d :=
  (TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj b)) d).symm
    ⟨S.value a b s, S.continuous_value a b s⟩

theorem toSSetObjEquiv_simplexApp (a b : ULift.{0} (Fin (l + 1))) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a b).obj d) (u : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj b)) d (S.simplexApp a b d s) u =
      S.value a b s u :=
  congrArg (fun f => f u) (Equiv.apply_symm_apply
    (TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj b)) d)
    ⟨S.value a b s, S.continuous_value a b s⟩)

/-- The coherent diagram of morphisms of little cubes. -/
def diagram : Diagram S.obj where
  app := S.simplexApp
  app_map a b {d d'} g s := by
    refine (TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj b)) d').injective
      (ContinuousMap.ext fun u => ?_)
    rw [CubeFam.toSSetObjEquiv_map, toSSetObjEquiv_simplexApp, toSSetObjEquiv_simplexApp]
    refine crossHom_congr _ _ _ _ fun p _ _ => ?_
    show S.assign _ p = S.assign _ p
    rw [stdSimplex.map_comp_apply]
    rfl
  app_id a d := by
    rw [← constSimplex_id]
    refine (TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj a)) d).injective
      (ContinuousMap.ext fun u => ?_)
    rw [CubeFam.toSSetObjEquiv_constSimplex, toSSetObjEquiv_simplexApp]
    exact crossHom_self _ _ _
  app_comp a c b d s t := by
    refine (TopCat.toSSetObjEquiv (TopCat.of (S.obj a ⟶ S.obj b)) d).injective
      (ContinuousMap.ext fun u => ?_)
    rw [CubeFam.toSSetObjEquiv_sComp, toSSetObjEquiv_simplexApp, toSSetObjEquiv_simplexApp,
      toSSetObjEquiv_simplexApp]
    let f := S.crossTimes (Chains.comp s t)
    have hac : a.down ≤ c.down := le_of_chain s
    have hcb : c.down ≤ b.down := le_of_chain t
    have hs : S.value a c s u = crossHom (S.carries_mixed f u a.down) (S.tuple.monotone hac)
        (S.level.monotone hac) := by
      refine crossHom_congr _ _ _ _ fun p hp hp' => ?_
      show S.assign (stdSimplex.map (S.crossTimes s p.1) u) p =
        S.assign (stdSimplex.map (f p.1) u) p
      refine congrArg (fun g => S.assign (stdSimplex.map g u) p) (funext fun e => ?_)
      refine le_antisymm ?_ ?_
      · refine S.lastBelow_le fun j hj hjq => S.le_lastBelow ?_ hjq
        exact Or.inl hj
      · refine S.lastBelow_le fun j hj hjq => ?_
        rcases (show (⟨j⟩ : ULift _) ∈ (s.obj e).I ∪ (t.obj e).I from hj) with hj | hj
        · exact S.le_lastBelow hj hjq
        · have hcj : c.down ≤ j := (t.obj e).left_le _ hj
          exact absurd ((S.level.monotone hcj).trans hjq) (not_le.2 hp')
    have ht : S.value c b t u = crossHom (S.carries_mixed f u c.down) (S.tuple.monotone hcb)
        (S.level.monotone hcb) := by
      refine crossHom_congr _ _ _ _ fun p hp hp' => ?_
      show S.assign (stdSimplex.map (S.crossTimes t p.1) u) p =
        S.assign (stdSimplex.map (f p.1) u) p
      refine congrArg (fun g => S.assign (stdSimplex.map g u) p) (funext fun e => ?_)
      refine le_antisymm ?_ ?_
      · refine S.lastBelow_le fun j hj hjq => S.le_lastBelow ?_ hjq
        exact Or.inr hj
      · refine S.lastBelow_le fun j hj hjq => ?_
        rcases (show (⟨j⟩ : ULift _) ∈ (s.obj e).I ∪ (t.obj e).I from hj) with hj | hj
        · have hjc : j ≤ c.down := (s.obj e).le_right _ hj
          exact hjc.trans (S.le_lastBelow (t.obj e).left hp)
        · exact S.le_lastBelow hj hjq
    rw [hs, ht]
    exact (crossHom_comp (S.carries_mixed f u a.down) (S.carries_mixed f u c.down)
      (S.tuple.monotone hac) (S.tuple.monotone hcb) (S.level.monotone hac)
      (S.level.monotone hcb)).symm

/-- The simplex of little cubes of a crossing. -/
def toSimplex : (LittleCubesOperad n).obj (op ⦋l⦌) :=
  S.diagram.toFunctor

/-- The simplex of a restriction is the face or degeneracy of the simplex. -/
theorem toSimplex_comap {l' : ℕ} (g : ⦋l'⦌ ⟶ ⦋l⦌) :
    (S.comap g.toOrderHom).toSimplex = (LittleCubesOperad n).map g.op S.toSimplex := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d s
  refine (TopCat.toSSetObjEquiv (TopCat.of ((S.comap g.toOrderHom).obj i.as ⟶
    (S.comap g.toOrderHom).obj j.as)) d).injective (ContinuousMap.ext fun u => ?_)
  refine ((S.comap g.toOrderHom).toSSetObjEquiv_simplexApp i.as j.as s u).trans
    (Eq.trans ?_ (S.toSSetObjEquiv_simplexApp _ _ _ u).symm)
  refine crossHom_congr _ _ _ _ fun p hp hp' => ?_
  show S.assign (stdSimplex.map g.toOrderHom (stdSimplex.map _ u)) p = S.assign _ p
  refine (congrArg (fun w => S.assign w p) (stdSimplex.map_comp_apply _ _ _)).trans
    (congrArg (fun f => S.assign (stdSimplex.map f u) p) (funext fun e => ?_))
  let s' : (Chains (g.toOrderHom.uliftMap i.as) (g.toOrderHom.uliftMap j.as)).obj d :=
    Chains.push g.toOrderHom.uliftMap s
  show g.toOrderHom ((S.comap g.toOrderHom).lastBelow (s.obj e).I p.1) =
    S.lastBelow (s'.obj e).I p.1
  refine le_antisymm ?_ ?_
  · obtain ⟨h₁, h₂⟩ := (S.comap g.toOrderHom).lastBelow_mem (q := p.1) (s.obj e).left hp
    exact S.le_lastBelow ⟨_, h₁, rfl⟩ h₂
  · refine S.lastBelow_le ?_
    rintro j ⟨⟨c⟩, hc, hcj⟩ hjq
    obtain rfl : g.toOrderHom c = j := congrArg ULift.down hcj
    exact g.toOrderHom.monotone ((S.comap g.toOrderHom).le_lastBelow hc hjq)

/-- The chain of morphisms of a constant simplex of assignments. -/
def chainOfConst (A : ChainIndex x → BoxMap n)
    (hA : ∀ i, (chainForest x).Carries (S.tuple i) A) : ComposableArrows (CubeFam n) l where
  obj i := S.obj ⟨i⟩
  map h := crossHom (hA _) (S.tuple.monotone (leOfHom h)) (S.level.monotone (leOfHom h))
  map_id _ := crossHom_self _ _ _
  map_comp h h' := (crossHom_comp (hA _) (hA _) (S.tuple.monotone (leOfHom h))
    (S.tuple.monotone (leOfHom h')) (S.level.monotone (leOfHom h))
    (S.level.monotone (leOfHom h'))).symm

/-- For a constant simplex of assignments the simplex is that of a chain of morphisms. -/
theorem toSimplex_of_const (A : ChainIndex x → BoxMap n) (hS : ∀ t, S.assign t = A)
    (hA : ∀ i, (chainForest x).Carries (S.tuple i) A) :
    S.toSimplex = (LittleCubesOperad.ofNerve n).app (op ⦋l⦌) (S.chainOfConst A hA) := by
  refine EnrichedFunctor.ext _ (fun _ => rfl) fun i j => ?_
  refine (Category.comp_id _).trans ?_
  ext d s
  refine (TopCat.toSSetObjEquiv (TopCat.of (S.obj i.as ⟶ S.obj j.as)) d).injective
    (ContinuousMap.ext fun u => ?_)
  refine (S.toSSetObjEquiv_simplexApp i.as j.as s u).trans (Eq.trans ?_
    (CubeFam.toSSetObjEquiv_constSimplex
      ((S.chainOfConst A hA).map (homOfLE (le_of_chain s))) d u).symm)
  exact crossHom_congr _ _ _ _ fun p _ _ => congrFun (hS _) p

/-- The simplex lies over the chain of maps of pointed sets at its levels. -/
theorem proj_toSimplex :
    (LittleCubesOperad.proj n).app (op ⦋l⦌) S.toSimplex =
      (S.level.monotone.functor ⋙ x : ComposableArrows FinPtd.{0} l) := by
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j h => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  have key := CoherentNerve.underlying_map (show EnrichedFunctor SSet
    (SimplicialThickening (ULift.{0} (Fin (l + 1)))) (CubeFam n) from S.toSimplex)
    (edgePath (⟨i⟩ : ULift.{0} (Fin (l + 1))) ⟨j⟩ (leOfHom h))
  show (CubeFam.indexFunctor n).map ((CoherentNerve.underlying S.diagram.toFunctor).map
    (edgePath (⟨i⟩ : ULift.{0} (Fin (l + 1))) ⟨j⟩ (leOfHom h))) = _
  refine (congrArg (CubeFam.indexFunctor n).map key).trans ?_
  rw [CubeFam.homEquiv'_symm_eq]
  exact (congrArg CubeFam.Hom.index (S.toSSetObjEquiv_simplexApp _ _ _ _)).trans
    (index_crossHom _ _ _)

end Crossing

end ChainLevels

end FactorizationHomology

end
