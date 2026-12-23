import Canon.Lemmas.AlgebraicTopology.KanRealization.HomotopyGroups
import Canon.Lemmas.AlgebraicTopology.KanRealization.MapsOut
import Canon.Published3.SimplicialSet.HomotopyComparison

/-!
# The homotopy groups of a Kan complex from its pointed simplices

The map from the homotopy classes of pointed simplices of a Kan complex to the homotopy group of
its realization is a bijection, and the simplices of the next dimension give the products.

## Main results

* `Published3.simplicialHomotopyToTop_bijective`
* `Published3.simplicialHomotopyToTop_eq_mul_of_mulStruct`
-/

universe u

open CategoryTheory Simplicial SSet SimplexCube
open scoped unitInterval Topology

namespace Published3

variable {X : SSet.{u}} {n : ℕ} {x : X _⦋0⦌}

/-- The map of the cube onto the realized simplex that represents the classes of simplices. -/
private noncomputable def toRealized (n : ℕ) : C(I^(Fin n), |(Δ[n] : SSet.{u})|) :=
  (⟨_, (⦋n⦌ : SimplexCategory).toTopHomeo.symm.continuous⟩ : C(_, _)).comp (cubeSimplex n)

private theorem surjective_toRealized : Function.Surjective (toRealized.{u} n) :=
  (⦋n⦌ : SimplexCategory).toTopHomeo.symm.surjective.comp (cubeSimplex_surjective n)

private theorem eq_or_of_toRealized_eq {t t' : I^(Fin n)}
    (h : toRealized.{u} n t = toRealized n t') :
    t = t' ∨ t ∈ Cube.boundary (Fin n) ∧ t' ∈ Cube.boundary (Fin n) :=
  eq_or_mem_boundary_of_cubeSimplex_eq ((⦋n⦌ : SimplexCategory).toTopHomeo.symm.injective h)

private theorem mem_boundary_of_toRealized {t : I^(Fin n)}
    (h : toRealized.{u} n t ∈
      Set.range (SSet.toTop.map (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι)) :
    t ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi⟩ := (CobordismProgram.Realization.mem_range_toTop_boundary _).1 h
  exact mem_boundary_of_cubeSimplex_eq_zero (i := i)
    ((congrArg (fun p : _root_.stdSimplex ℝ (Fin (n + 1)) => p i)
      ((⦋n⦌ : SimplexCategory).toTopHomeo.apply_symm_apply _)).symm.trans hi)

/-- The loop of a pointed simplex is its realization on the cube. -/
private theorem loop_eq_comp_toRealized (f : Δ[n] ⟶ X) :
    (simplexMap (yonedaEquiv f)).comp (cubeSimplex n) =
      (SSet.toTop.map f).hom.comp (toRealized n) :=
  ContinuousMap.ext fun _ => simplexMap_yonedaEquiv _ _

/-- Maps of the realized simplex are homotopic relative to its boundary if they are so on the
cube. -/
private theorem homotopicRel_of_comp_toRealized {Z : Type*} [TopologicalSpace Z]
    {φ ψ : C(|(Δ[n] : SSet.{u})|, Z)}
    (h : (φ.comp (toRealized n)).HomotopicRel (ψ.comp (toRealized n)) (Cube.boundary (Fin n))) :
    φ.HomotopicRel ψ
      (Set.range (SSet.toTop.map (boundary n : (Δ[n] : SSet.{u}).Subcomplex).ι)) := by
  obtain ⟨H⟩ := h
  have : T2Space |(Δ[n] : SSet.{u})| := t2Space_toTop
  obtain ⟨K, hK⟩ := exists_factor ((ContinuousMap.id I).prodMap (toRealized.{u} n))
    (Function.surjective_id.prodMap surjective_toRealized) H.toContinuousMap
    fun ⟨τ, a⟩ ⟨τ', a'⟩ h => by
      obtain ⟨rfl, h'⟩ := Prod.ext_iff.1 h
      rcases eq_or_of_toRealized_eq h' with rfl | ⟨ha, ha'⟩
      · rfl
      · exact (H.eq_fst τ ha).trans ((congrArg φ h').trans (H.eq_fst τ ha').symm)
  refine ⟨⟨⟨K, fun p => ?_, fun p => ?_⟩, fun τ p hp => ?_⟩⟩ <;>
    obtain ⟨t, rfl⟩ := surjective_toRealized p
  · exact (hK (0, t)).trans (H.apply_zero t)
  · exact (hK (1, t)).trans (H.apply_one t)
  · exact (hK (τ, t)).trans (H.eq_fst τ (mem_boundary_of_toRealized hp))

/-- For a Kan complex the homotopy classes of pointed simplices are the elements of the homotopy
group of the realization. -/
theorem simplicialHomotopyToTop_bijective [KanComplex X] :
    Function.Bijective (simplicialHomotopyToTop X n x) := by
  constructor
  · intro c d h
    obtain ⟨f, rfl⟩ := c.eq_homotopyClass
    obtain ⟨g, rfl⟩ := d.eq_homotopyClass
    have h' : ((simplexMap (yonedaEquiv f.map)).comp (cubeSimplex n)).HomotopicRel
        ((simplexMap (yonedaEquiv g.map)).comp (cubeSimplex n)) (Cube.boundary (Fin n)) :=
      Quotient.exact h
    rw [loop_eq_comp_toRealized, loop_eq_comp_toRealized] at h'
    obtain ⟨K, h₀, h₁, hK⟩ :=
      (homotopicRel_toTop_map_iff _ _ _).1 (homotopicRel_of_comp_toRealized h')
    exact RelativeMorphism.Homotopy.eq ⟨K, h₀, h₁, hK.trans (congrArg _ f.comm)⟩
  · rintro ⟨γ⟩
    have : T2Space |(Δ[n] : SSet.{u})| := t2Space_toTop
    obtain ⟨F, hF⟩ := exists_factor (toRealized.{u} n) surjective_toRealized γ.1
      fun a a' h => (eq_or_of_toRealized_eq h).elim (congrArg _)
        fun h' => (GenLoop.boundary γ a h'.1).trans (GenLoop.boundary γ a' h'.2).symm
    obtain ⟨f, hf, ⟨H⟩⟩ := exists_hom_homotopicRel (boundary n) (SSet.const x) F fun a => by
      obtain ⟨t, ht⟩ := surjective_toRealized.{u} (SSet.toTop.map (boundary n).ι a)
      rw [toTop_map_const, ← ht, hF]
      exact GenLoop.boundary γ t (mem_boundary_of_toRealized ⟨a, ht.symm⟩)
    have hγ : γ.1 = F.comp (toRealized n) := ContinuousMap.ext fun t => (hF t).symm
    refine ⟨(⟨f, hf⟩ : X.PtSimplex n x).homotopyClass, Quotient.sound (Setoid.symm ?_)⟩
    change γ.1.HomotopicRel ((simplexMap (yonedaEquiv f)).comp (cubeSimplex n)) _
    rw [loop_eq_comp_toRealized, hγ]
    exact ⟨{ toFun := fun p => H (p.1, toRealized n p.2)
             continuous_toFun := by fun_prop
             map_zero_left := fun t => H.map_zero_left _
             map_one_left := fun t => H.map_one_left _
             prop' := fun r t ht => H.prop' r _ (toTopHomeo_symm_cubeSimplex_mem ht) }⟩

private theorem isSphere (f : X.PtSimplex (n + 1) x) : IsSphere x (yonedaEquiv f.map) :=
  fun i => (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg yonedaEquiv (f.δ_map i))

private theorem sphereClass_eq_toTop {f : X.PtSimplex (n + 1) x}
    {s : {s : X _⦋n + 1⦌ // IsSphere x s}} (hs : s.1 = yonedaEquiv f.map) :
    sphereClass s = simplicialHomotopyToTop X (n + 1) x f.homotopyClass := by
  obtain ⟨s, h⟩ := s
  obtain rfl : s = _ := hs
  rfl

/-- If `g`, `fg` and `f` are the last three faces of a simplex whose other faces are constant, then
the class of `fg` in the homotopy group of the realization is the product of those of `g` and
`f`. -/
theorem simplicialHomotopyToTop_eq_mul_of_mulStruct {f g fg : X.PtSimplex (n + 1) x}
    (h : PtSimplex.MulStruct f g fg (Fin.last n)) :
    simplicialHomotopyToTop X (n + 1) x fg.homotopyClass =
      simplicialHomotopyToTop X (n + 1) x g.homotopyClass *
        simplicialHomotopyToTop X (n + 1) x f.homotopyClass := by
  have hδ (i : Fin (n + 3)) {s : X.PtSimplex (n + 1) x} (hi : stdSimplex.δ i ≫ h.map = s.map) :
      X.δ i (yonedaEquiv h.map) = yonedaEquiv s.map :=
    (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg _ hi)
  have h0 := hδ (Fin.natAdd n 0) h.δ_castSucc_castSucc_map
  have h1 := hδ (Fin.natAdd n 1) h.δ_succ_castSucc_map
  have h2 := hδ (Fin.natAdd n 2) h.δ_succ_succ_map
  have key := sphereClass_mul (v := x) (y := yonedaEquiv h.map)
    (fun i hi => (stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans
      (congrArg yonedaEquiv (h.δ_map_of_lt i hi)))
    (Fin.forall_fin_succ.2 ⟨h0 ▸ isSphere g, Fin.forall_fin_succ.2
      ⟨h1 ▸ isSphere fg, Fin.forall_fin_succ.2 ⟨h2 ▸ isSphere f, fun i => i.elim0⟩⟩⟩)
  rwa [sphereClass_eq_toTop h0, sphereClass_eq_toTop h2, sphereClass_eq_toTop h1, eq_comm] at key

end Published3
