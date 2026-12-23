/-
The homology of the maps out of a commutative dg algebra, as a module over the homology in degree
zero.
-/
import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.ComplementaryLemmas.KoszulDuality.FreeRankOne

/-!
# Maps out of the algebra

A map of dg modules from a commutative dg algebra `R` to a dg module is determined by its value at
`1`.  This identifies the homology of the complex of maps with the homology of the module, together
with the actions of `H₀(R)`.

## Main result

* `DerivedGeometry.DGModule.existsUnique_homHomology_self`: the value at `1` is an isomorphism of
  modules over `H₀(R)`.
-/

universe u

open ComplementaryLemmas.KoszulDuality

namespace DerivedGeometry.DGModule

variable {k : Type u} [CommRing k] {A : DGAlgCat.{u} k} {N : DGModule A} {n : ℤ}

/-- A map of degree `n` out of a dg algebra is determined by its value at `1`. -/
theorem eq_of_apply_one_eq {f g : (self A).carrier →+ N.carrier} (hf : f ∈ gradedHom (self A) N n)
    (hg : g ∈ gradedHom (self A) N n) (h : f (1 : A.carrier) = g (1 : A.carrier)) : f = g := by
  refine AddMonoidHom.ext fun a : A.carrier => ?_
  induction a using DirectSum.Decomposition.inductionOn A.deg with
  | zero => exact f.map_zero.trans g.map_zero.symm
  | add a b ha hb => exact (f.map_add a b).trans ((congrArg₂ _ ha hb).trans (g.map_add a b).symm)
  | @homogeneous e a =>
    rw [← show (a : A.carrier) • (1 : A.carrier) = a from mul_one _]
    exact (hf.2 a.2 _).trans ((congrArg _ (congrArg _ h)).trans (hg.2 a.2 _).symm)

/-- The value at `1` of the differential of a map. -/
theorem homD_apply_one (f : (self A).carrier →+ N.carrier) :
    homD (self A) N n f (1 : A.carrier) = N.d (f (1 : A.carrier)) := by
  have h : f ((self A).d (1 : A.carrier)) = 0 := (congrArg f (DGAlgCat.d_unit A)).trans f.map_zero
  exact (congrArg (N.d _ - (n.negOnePow : ℤ) • ·) h).trans (by rw [smul_zero, sub_zero])

/-- The value at `1` of a cycle of maps is a cycle. -/
theorem apply_one_mem_cycles (f : homCycles (self A) N n) : f.1 (1 : A.carrier) ∈ N.cycles n :=
  ⟨by simpa using f.2.1.1 (SetLike.one_mem_graded A.deg),
    (homD_apply_one (n := n) f.1).symm.trans (DFunLike.congr_fun f.2.2 _)⟩

/-- A cycle of maps out of a dg algebra is a boundary when its value at `1` is a boundary. -/
theorem mem_homBoundaries_of_apply_one {f : (self A).carrier →+ N.carrier}
    (hf : f ∈ homCycles (self A) N n) (h : f (1 : A.carrier) ∈ N.boundaries n) :
    f ∈ homBoundaries (self A) N n := by
  obtain ⟨y, hy, h⟩ := h
  have hr := rightMul_mem N hy
  refine ⟨rightMul N (n + 1) y, hr, eq_of_apply_one_eq ?_ hf.1 ?_⟩
  · simpa using homD_mem _ _ hr
  · exact (homD_apply_one _).trans ((congrArg _ (rightMul_one N _ y)).trans h)

/-- Each cycle is the value at `1` of a cycle of maps. -/
theorem rightMul_mem_homCycles {x : N.carrier} (hx : x ∈ N.cycles n) :
    rightMul N n x ∈ homCycles (self A) N n :=
  ⟨rightMul_mem N hx.1, eq_of_apply_one_eq (homD_mem _ _ (rightMul_mem N hx.1)) (zero_mem _)
    ((homD_apply_one _).trans ((congrArg _ (rightMul_one N _ x)).trans hx.2))⟩

/-- **The homology of the maps out of the algebra.**  For a dg module `N` over a commutative dg
algebra `R` exactly one isomorphism of modules over `H₀(R)` from the homology of the maps `R ⟶ N` of
degree `n` onto the homology `Hₙ(N)` takes the class of each cycle to the class of its value at
`1`. -/
theorem existsUnique_homHomology_self {R : CommDGAlgCat.{u} k} (N : DGModule R.obj) (n : ℤ) :
    ∃! e : homHomology (self R.obj) N n ≃ₗ[CommDGAlgCat.zeroHomology R] N.homology n,
      ∀ f : homCycles (self R.obj) N n,
        e (homClass f) = QuotientAddGroup.mk ⟨f.1 (1 : R.obj.carrier), apply_one_mem_cycles f⟩ := by
  let v : homCycles (self R.obj) N n →+ N.homology n :=
    AddMonoidHom.mk' (fun f => QuotientAddGroup.mk ⟨f.1 (1 : R.obj.carrier),
      apply_one_mem_cycles f⟩) fun f g => rfl
  have hv (f) : v f = 0 ↔ f ∈ (homBoundaries (self R.obj) N n).addSubgroupOf _ := by
    refine (QuotientAddGroup.eq_zero_iff _).trans ⟨mem_homBoundaries_of_apply_one f.2, ?_⟩
    rintro ⟨g, hg, h⟩
    exact ⟨g (1 : R.obj.carrier), by simpa [add_comm] using hg.1 (SetLike.one_mem_graded R.obj.deg),
      (homD_apply_one g).symm.trans (DFunLike.congr_fun h _)⟩
  let e := QuotientAddGroup.lift _ v fun f hf => (hv f).2 hf
  have he : Function.Bijective e := by
    refine ⟨(injective_iff_map_eq_zero e).2 fun c hc => ?_, fun c => ?_⟩
    · induction c using QuotientAddGroup.induction_on with
      | H f => exact (QuotientAddGroup.eq_zero_iff f).2 ((hv f).1 hc)
    · induction c using QuotientAddGroup.induction_on with
      | H x => exact ⟨homClass ⟨_, rightMul_mem_homCycles x.2⟩,
          congrArg QuotientAddGroup.mk (Subtype.ext (rightMul_one N n x.1))⟩
  refine ⟨(AddEquiv.ofBijective e he).toLinearEquiv fun r c => ?_, fun f => rfl,
    fun e' he' => LinearEquiv.ext fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    induction c using QuotientAddGroup.induction_on with
    | H f => rfl
  · induction c using QuotientAddGroup.induction_on with
    | H f => exact he' f

end DerivedGeometry.DGModule
