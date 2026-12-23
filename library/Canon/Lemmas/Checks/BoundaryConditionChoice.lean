/-
Several boundary conditions for one field theory.
-/
import Canon.Bordism.Higher.DBrane
import Canon.Lemmas.Bordism.Higher.HalfCircleClosed
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.HigherCat.BarGammaMonoidal

/-!
# Boundary conditions are additional data

A boundary condition extends a field theory to the manifolds with boundary, and there may be more
than one way to do so.  Here the field theory is the trivial one, with no direction and with values
in a commutative monoid `M`, and `c` is an idempotent element of `M`.  The rule that sends a compact
manifold to `c` if its boundary is not empty, and to `0` if it is closed, is a symmetric monoidal
functor on the manifolds with boundary, and it is a boundary condition for the trivial theory.

## Main results

* `Checks.BoundaryConditionChoice.isDBrane_boundaryTrans`: this functor is a boundary condition for
  the trivial theory.
* `Checks.BoundaryConditionChoice.exists_isDBrane_not_equivalent`: on framed curves the trivial
  theory has two boundary conditions that are not equivalent; they differ on a half circle.
-/

noncomputable section

open CategoryTheory Simplicial Opposite Bundle HigherCat HigherCat.NUpleSimplicialSpace HigherBord

namespace Checks.BoundaryConditionChoice

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {r n m m' l l' : ℕ} {k k' : Fin 0 → ℕ} {M : Type} [AddCommMonoid M]

/-- If a family of closed manifolds crosses the hyperplane transversally and meets it somewhere,
then it meets it over every parameter. -/
theorem exists_mem_graphInf_wall (σ : StrSimplex F E r n 0 k l)
    (htr : ∀ z ∈ σ.graphInf, z.1.1.1 0 = 0 →
      ∃ z' ∈ σ.graphInf, z'.1.1 = z.1.1 ∧ z'.1.2.1 0 ≠ 0)
    (h : (σ.graphInf ∩ GraphInf.wall F E 0 l).Nonempty) (s : ExtSimplex l) :
    ∃ z ∈ σ.graphInf ∩ GraphInf.wall F E 0 l, z.1.1.2.2 = s := by
  have := ExtSimplex.preconnectedSpace l
  have hcont : Continuous fun x : Total r 0 l => extendZero r x.1 0 := by
    unfold extendZero
    by_cases hr : 0 < r
    · simp only [hr, dite_true]
      exact (continuous_apply _).comp continuous_fst
    · simp only [hr, dite_false]
      exact continuous_const
  set T : Set (ExtSimplex l) :=
    {s' | ∃ x ∈ σ.M ∩ {x : Total r 0 l | extendZero r x.1 0 = 0}, x.2.2 = s'}
  have hopen : IsOpen T := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, ⟨hx, hx0⟩, rfl⟩
    obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
    obtain ⟨z', ⟨q, rfl⟩, hz'x, hv⟩ := htr z hz (by rw [hzx]; exact hx0)
    have hqx : q.1.1 = x := Total.toInf_injective (hz'x.trans hzx)
    replace hv : extendZero r q.1.2.1 0 ≠ 0 := hv
    have hr : 0 < r := by
      by_contra hr
      exact hv (by simp [extendZero, hr])
    rw [extendZero_zero hr] at hv
    filter_upwards [σ.toPBordSimplex.setOf_exists_mem_coord_mem_nhds hx ⟨0, hr⟩ (hqx ▸ q.2.2) hv]
    rintro s' ⟨y, hy, hy0, hys⟩
    exact ⟨y, ⟨hy, (extendZero_zero hr y.1).trans
      (hy0.trans ((extendZero_zero hr x.1).symm.trans hx0))⟩, hys⟩
  obtain ⟨_, ⟨q, rfl⟩, hz₀⟩ := h
  have hclopen : IsClopen T :=
    ⟨σ.toPBordSimplex.isClosed_setOf_exists_mem_inter (isClosed_eq hcont continuous_const), hopen⟩
  have hmem : s ∈ T := hclopen.eq_univ ⟨_, q.1.1, ⟨q.2.1, hz₀⟩, rfl⟩ ▸ Set.mem_univ s
  obtain ⟨x, ⟨hx, hx0⟩, rfl⟩ := hmem
  obtain ⟨z, hz, hzx⟩ := σ.exists_mem_graphInf_of_mem hx
  refine ⟨z, ⟨hz, ?_⟩, congrArg (fun y : TotalInf 0 l => y.2.2) hzx⟩
  change z.1.1.1 0 = 0
  rw [hzx]
  exact hx0

/-- A coloured boundary that is not empty has a point over every parameter. -/
theorem exists_mem_colouredBoundary (p : StableBdryTuple F E n 0 m k l) (β : Fin m)
    (h : (p.colouredBoundary β).Nonempty) (s : ExtSimplex l) :
    ∃ z ∈ p.colouredBoundary β, z.1.1.2.2 = s := by
  obtain ⟨q, -, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, -, hσ⟩ := hr β
  have e : p.colouredBoundary β = σ.graphInf ∩ GraphInf.wall F E 0 l := by
    rw [StableBdryTuple.colouredBoundary, hG β, ← hσ, Set.inter_assoc]
    exact congrArg _ (Set.inter_eq_right.2 fun z hz => le_of_eq (Eq.symm hz))
  rw [e] at h ⊢
  exact exists_mem_graphInf_wall σ (hσ ▸ (htr β).1) h s

variable (F E) in
/-- The map from the compact manifolds with boundary to a commutative monoid that sends a manifold
to the idempotent element `c` if its boundary is not empty, and to `0` otherwise. -/
def boundaryTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordStrBdryGamma F E n 0 ⟶ (gammaConst 0).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun L => ↾fun p : StableBdryTuple F E n 0 m (fun i => (K.unop i).len)
            L.unop.len => nonemptyTuple c p.colouredBoundary
          naturality := fun L L' f => by
            ext p
            exact nonemptyTuple_congr c fun β =>
              ⟨fun ⟨z, hz⟩ => ⟨GraphInf.map f.unop.toOrderHom z, hz⟩,
                fun h => GraphInf.nonempty_preimage_map _ (exists_mem_colouredBoundary p β h)⟩ }
      naturality := fun K K' g => by
        ext L p
        exact nonemptyTuple_congr c fun _ =>
          ⟨fun ⟨z, hz⟩ => ⟨z, hz.1.1, hz.2⟩, fun ⟨z, hz⟩ => ⟨z, ⟨hz.1, fun i => i.elim0⟩, hz.2⟩⟩ }
  naturality m m' f := by
    ext K L p
    refine Eq.trans ?_ (gammaPush_nonemptyTuple hc f.hom.toFun _).symm
    exact congrArg (nonemptyTuple c) (funext fun _ => Set.iUnion₂_inter _ _)

/-- On the closed manifolds the map is zero. -/
theorem inclusion_comp_boundaryTrans (n : ℕ) (c : M) (hc : c + c = c) :
    PBordStrBdryGamma.inclusion F E n 0 ≫ boundaryTrans F E n c hc =
      gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
        ((Functor.const _).obj (AddCommMonCat.of M)) := by
  ext m K L p : 8
  refine funext fun β => if_neg ?_
  rintro ⟨z, hz, hz0⟩
  exact Set.disjoint_left.1 (GraphInf.disjoint_shift_wall _) hz hz0

/-- A commutative monoid is a symmetric monoidal higher category without any directions. -/
private theorem isSymmetricMonoidalComplete (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of M)) :=
  ⟨⟨fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩, fun m l =>
    isWeakEquivalence_pi_lift_gammaMonoid _ m l⟩, fun m => ⟨⟨fun i => i.elim0, fun i => i.elim0⟩,
      fun _ => inferInstanceAs (SSet.KanComplex (discrete.obj (Fin m → M))), fun i => i.elim0⟩⟩

/-- The functor that tells whether the boundary is empty is a boundary condition for the trivial
theory, the functor of the zero map. -/
theorem isDBrane_boundaryTrans (n : ℕ) (c : M) (hc : c + c = c) :
    IsDBrane (symmMonoidalFun.ofNatTrans (boundaryTrans F E n c hc))
      (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans (PBordStrGamma F E n 0)
        ((Functor.const _).obj (AddCommMonCat.of M)))) := by
  refine ⟨isSymmetricMonoidalComplete M, ?_⟩
  rw [symmMonoidalFun.objMap_precomp_ofNatTrans, inclusion_comp_boundaryTrans]
  exact Eq.refl (SSet.π₀.mk _)

/-- A boundary condition is not determined by its field theory.  For framed curves and values in the
extended natural numbers the trivial theory has two boundary conditions that are not equivalent as
symmetric monoidal functors. -/
theorem exists_isDBrane_not_equivalent :
    ∃ Zb Zb' : (symmMonoidalFun (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 0)
        ((gammaConst 0).obj (AddCommMonCat.of ℕ∞))).Obj,
      ∃ Z, IsDBrane Zb Z ∧ IsDBrane Zb' Z ∧ ¬ IsEquivalentObj _ Zb Zb' := by
  refine ⟨_, _, _, isDBrane_boundaryTrans 1 ⊤ (top_add ⊤), isDBrane_boundaryTrans 1 0 (add_zero 0),
    fun h => ?_⟩
  have h1 := congrFun (symmMonoidalFun.app_eq_of_isEquivalentObj_ofNatTrans h
    PBordStrBdryGamma.halfClosedCircle) 0
  exact ENat.top_ne_zero
    ((if_pos PBordStrBdryGamma.colouredBoundary_halfClosedCircle_nonempty).symm.trans
      (h1.trans (ite_self 0)))

end Checks.BoundaryConditionChoice
