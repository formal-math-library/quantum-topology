/-
The fundamental family of the lifted cells of the triangulated three-torus.
-/
import Canon.Lemmas.EulerStructure.Quotient
import Canon.Lemmas.EulerStructure.TorusKuhnCorrespondence
import Canon.Lemmas.Triangulation.SimplexDifferential
import Canon.Lemmas.Triangulation.SimplicialCycle
import Canon.Lemmas.Triangulation.TorusKuhnCellSimplices
import Canon.EulerStructure.Torsion

/-!
# The fundamental family of the lifted cells

Let `p : E → ℝ³ / ℤ³` be a covering and `Φ : ℝ³ → E` a map over the torus.  The images under `Φ`
of the lifted cells of the Kuhn triangulation form a fundamental family.  The barycentres of the
lifted cells lie in the open cube of side `1` about `TorusKuhn.cubeCentre`, so the Euler
structure of the family is that of every Euler chain through the barycentres inside this cube.

## Main definitions

* `TorusKuhn.LiftedCell.liftedFamily`: the family.

## Main results

* `TorusKuhn.LiftedCell.isFamilyOf_liftedFamily`: its Euler structure.
-/

open Set Metric Topology Topology.CWComplex AlgebraicTopology AbstractSimplicialComplex
  Manifold.FlatTorus

namespace TorusKuhn.LiftedCell

attribute [local instance] torusKuhnCW finite_torusKuhnCW

/-- The correspondence of the lifted cells and the simplices. -/
noncomputable def cellSimplex (n : ℕ) :
    Fin (cells n).length ≃ (triangulation 3).Simplex n :=
  (exists_equiv_simplex n).choose

/-- The simplex of a lifted cell. -/
theorem cellSimplex_val (n : ℕ) (i : Fin (cells n).length) :
    (cellSimplex n i).1 = vertices (cells n)[i] :=
  (exists_equiv_simplex n).choose_spec i

/-- The lifted cell of a simplex. -/
noncomputable def cellOf {n : ℕ} (q : (triangulation 3).Simplex n) : List ℕ :=
  (cells n)[(cellSimplex n).symm q]

/-- The lifted cell of a simplex is a cell over its vertices. -/
theorem cellOf_spec {n : ℕ} (q : (triangulation 3).Simplex n) :
    cellOf q ∈ cells n ∧ q.1 = vertices (cellOf q) := by
  refine ⟨List.getElem_mem _, ?_⟩
  conv_lhs => rw [← (cellSimplex n).apply_symm_apply q]
  exact cellSimplex_val n _

/-- The vertices of a simplex as vertices of the torus, in their order. -/
noncomputable def torusVertex {n : ℕ} (q : (triangulation 3).Simplex n) :
    Fin (n + 1) ↪o Fin (3 ^ 3) :=
  q.vertex

/-- The vertices below the lifted cell of a simplex are the vertices of the simplex. -/
theorem vertices_cellOf {n : ℕ} (q : (triangulation 3).Simplex n) :
    vertices (cellOf q) = Finset.univ.map (torusVertex q).toEmbedding :=
  (cellOf_spec q).2.symm.trans (Finset.map_orderEmbOfFin_univ q.1 q.2.2).symm

/-- The barycentric coordinates of a point of a simplex at the vertices of the torus. -/
noncomputable def torusCoord {n : ℕ} (q : (triangulation 3).Simplex n)
    (x : stdSimplex ℝ (Fin (n + 1))) : Fin (3 ^ 3) → ℝ :=
  (stdSimplex.map (torusVertex q) x : Fin (3 ^ 3) → ℝ)

/-- The coordinate at a vertex of the simplex. -/
theorem torusCoord_apply {n : ℕ} (q : (triangulation 3).Simplex n)
    (x : stdSimplex ℝ (Fin (n + 1))) (i : Fin (n + 1)) : torusCoord q x (torusVertex q i) = x i :=
  q.map_vertex_apply x i

/-- The coordinates vanish at the other vertices. -/
theorem torusCoord_eq_zero {n : ℕ} (q : (triangulation 3).Simplex n)
    (x : stdSimplex ℝ (Fin (n + 1))) {k : Fin (3 ^ 3)} (hk : k ∉ vertices (cellOf q)) :
    torusCoord q x k = 0 :=
  (map_mem_closedFace (torusVertex q) (s := vertices (cellOf q))
    (fun i => by simp [vertices_cellOf]) x).2 k hk

/-- A lifted cell as an affine simplex of `ℝ³`, its vertices in the order of the torus. -/
noncomputable def liftMap (c : List ℕ) {n : ℕ} (q : (triangulation 3).Simplex n) :
    C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin 3)) where
  toFun x := liftPoint c (torusCoord q x)
  continuous_toFun := (liftPoint c).continuous_of_finiteDimensional.comp
    (continuous_subtype_val.comp (stdSimplex.continuous_map _))

/-- The lifted cell of a simplex lies over the simplex. -/
theorem proj_liftMap {n : ℕ} (q : (triangulation 3).Simplex n) (x : stdSimplex ℝ (Fin (n + 1))) :
    proj (liftMap (cellOf q) q x) = q.toSingular x :=
  proj_liftPoint (lt_four_of_simplex q) (cellOf_spec q).1
    ⟨torusCoord q x, (triangulation 3).complex.map_mem_realization q.vertex q.2.1
      (Finset.orderEmbOfFin_mem _ _) x⟩ fun _ hk => torusCoord_eq_zero q x hk

variable {E : Type} [TopologicalSpace E] {p : C(E, Manifold.FlatTorus 3)}
  (hp : IsCoveringMap p) (Φ : C(EuclideanSpace ℝ (Fin 3), E)) (hΦ : ∀ x, p (Φ x) = proj x)

/-- The fundamental family of the lifted cells. -/
noncomputable def liftedFamily : FundamentalFamily p :=
  FundamentalFamily.mk hp
    (fun _ i => TriangulationB.ballLift (Φ.comp (liftMap (cellOf i.down) i.down)))
    fun n i v => by
      show p (Φ (liftMap (cellOf i.down) i.down
        ((stdSimplex.toClosedBallHomeomorph n).symm v))) = _
      rw [hΦ, proj_liftMap i.down]
      exact (i.down.cellFun_coe v).symm

/-- The map from `ℝ³` onto the open cube about `cubeCentre` that gives the cube chart. -/
noncomputable def cubeLift : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) where
  toFun w := cubeCentre + WithLp.toLp 2 fun i => squash (100 * w i) / 2
  continuous_toFun := continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_squash.comp (continuous_const.mul (EuclideanSpace.proj i).continuous)).div_const 2))

/-- The cube map lies over the cube chart. -/
theorem proj_cubeLift (w : EuclideanSpace ℝ (Fin 3)) :
    proj (cubeLift w) = cubeChart cubeCentre w := rfl

/-- A point of the open cube of side `1` is in the image of the cube map. -/
theorem exists_cubeLift_eq {x : EuclideanSpace ℝ (Fin 3)} (hx : ∀ i, |x i - 25 / 48| < 1 / 2) :
    ∃ w, cubeLift w = x := by
  refine ⟨WithLp.toLp 2 fun i => 2 * (x i - 25 / 48) / (1 - |2 * (x i - 25 / 48)|) / 100, ?_⟩
  ext i
  show (25 / 48 : ℝ) +
    squash (100 * (2 * (x i - 25 / 48) / (1 - |2 * (x i - 25 / 48)|) / 100)) / 2 = x i
  have h : |2 * (x i - 25 / 48)| < 1 := by
    rw [abs_mul, abs_two]
    linarith [hx i]
  rw [mul_div_cancel₀ _ (by norm_num : (100 : ℝ) ≠ 0), squash_div_one_sub_abs h]
  ring

set_option maxRecDepth 100000 in
/-- The coordinates of the points of a lifted cell are not all `0` and are at most `3`. -/
theorem sum_coord_pos : ∀ n < 4, ∀ c ∈ cells n, ∀ j : Fin 3,
    0 < ∑ k ∈ vertices c, coord (pointOver c k) (4 ^ (j : ℕ)) ∧
    ∑ k ∈ vertices c, coord (pointOver c k) (4 ^ (j : ℕ)) ≤ 3 * (n + 1) := by
  decide +kernel

/-- **The barycentre of a lifted cell lies in the open cube.** -/
theorem exists_cubeLift_eq_barycentre {n : ℕ} (q : (triangulation 3).Simplex n) :
    ∃ w, cubeLift w = liftMap (cellOf q) q stdSimplex.barycenter := by
  refine exists_cubeLift_eq fun j => ?_
  have hn := lt_four_of_simplex q
  obtain ⟨h0, h3⟩ := sum_coord_pos n hn _ (cellOf_spec q).1 j
  have hb : ∀ k ∈ vertices (cellOf q),
      torusCoord q stdSimplex.barycenter k = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    intro k hk
    rw [vertices_cellOf] at hk
    obtain ⟨l, -, rfl⟩ := Finset.mem_map.1 hk
    refine (torusCoord_apply q _ l).trans ?_
    show ((Fintype.card (Fin (n + 1)) : ℝ))⁻¹ = _
    rw [Fintype.card_fin]
  show |liftPoint (cellOf q) (torusCoord q stdSimplex.barycenter) j - 25 / 48| < 1 / 2
  rw [liftPoint_apply, Finset.sum_congr rfl fun k hk => by rw [hb k hk], ← Finset.mul_sum,
    ← Nat.cast_sum]
  have h0' : (1 : ℝ) ≤ ((∑ k ∈ vertices (cellOf q),
      coord (pointOver (cellOf q) k) (4 ^ (j : ℕ)) : ℕ) : ℝ) := by exact_mod_cast h0
  have h3' : ((∑ k ∈ vertices (cellOf q), coord (pointOver (cellOf q) k) (4 ^ (j : ℕ)) : ℕ) : ℝ) ≤
      3 * ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h3
  have hn1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
  have hn4 : ((n + 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hn
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  rw [inv_mul_eq_div, div_div]
  have hl : (1 : ℝ) / 12 ≤ (∑ k ∈ vertices (cellOf q),
      coord (pointOver (cellOf q) k) (4 ^ (j : ℕ)) : ℕ) / (((n + 1 : ℕ) : ℝ) * 3) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hu : (∑ k ∈ vertices (cellOf q), coord (pointOver (cellOf q) k) (4 ^ (j : ℕ)) : ℕ) /
      (((n + 1 : ℕ) : ℝ) * 3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [abs_lt]
  constructor <;> linarith

/-- The segment of `ℝ³` from the origin to a point. -/
noncomputable def radial (w : EuclideanSpace ℝ (Fin 3)) :
    C(stdSimplex ℝ (Fin 2), EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun s => s.1 1 • w,
    ((continuous_apply 1).comp continuous_subtype_val).smul continuous_const⟩

/-- **The Euler structure of the lifted family**: that of an Euler chain through the barycentres
inside the image of the ball under the cube chart. -/
theorem isFamilyOf_liftedFamily (ξ : EulerChain (Manifold.FlatTorus 3))
    (hpoint : ∀ k, ξ.point k = (triangulation 3).barycentre k.2.down.1 k.2.down.2.1)
    (hchain : ∃ ζ : (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
            (TopCat.of ↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1))).X 1,
        ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom
            (⟨Subtype.val, continuous_subtype_val⟩ :
              C(↥(cubeChart cubeCentre '' ball (0 : EuclideanSpace ℝ (Fin 3)) 1),
                Manifold.FlatTorus 3)))).f 1).hom ζ = ξ.chain) :
    IsEulerTorsion.IsFamilyOf (liftedFamily hp Φ hΦ) (EulerStructure.mk ξ) := by
  choose w hw using fun k : Σ n, cell (univ : Set (Manifold.FlatTorus 3)) n =>
    exists_cubeLift_eq_barycentre k.2.down
  have hchart : IsOpenEmbedding (cubeChart (d := 3) cubeCentre) := isOpenEmbedding_cubeChart _
  let g : C(EuclideanSpace ℝ (Fin 3), Manifold.FlatTorus 3) :=
    ⟨cubeChart cubeCentre, hchart.continuous⟩
  let σ : (Σ n, cell (univ : Set (Manifold.FlatTorus 3)) n) → C(stdSimplex ℝ (Fin 2), E) :=
    fun k => Φ.comp (cubeLift.comp (radial (w k)))
  have hpσ : ∀ k, p.comp (σ k) = g.comp (radial (w k)) := fun k => ContinuousMap.ext fun s => by
    exact (hΦ _).trans (proj_cubeLift _)
  have hend : ∀ k, σ k (stdSimplex.vertex 1) =
      Φ (liftMap (cellOf k.2.down) k.2.down stdSimplex.barycenter) := fun k => by
    show Φ (cubeLift ((stdSimplex.vertex 1 : stdSimplex ℝ (Fin 2)).1 1 • w k)) = _
    simp [hw]
  have hpend : ∀ k, p (σ k (stdSimplex.vertex 1)) = ξ.point k := fun k => by
    rw [hend, hΦ, proj_liftMap k.2.down, hpoint,
      TriangulationB.Simplex.toSingular_barycenter]
  let ξ' : EulerChain (Manifold.FlatTorus 3) :=
    { chain := signedCellSum fun k => simplexChain (p.comp (σ k))
      point := ξ.point
      point_mem := ξ.point_mem
      d_chain := by
        rw [d_signedCellSum_simplexChain]
        have h0 : (fun k => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
            ((p.comp (σ k)) (stdSimplex.vertex 0)))) =
            fun _ => simplexChain (ContinuousMap.const (stdSimplex ℝ (Fin 1))
              (g 0)) := funext fun k => by
          rw [hpσ]
          simp [radial]
        rw [h0, signedCellSum_const, signedCellSum_one_torusKuhnCW, zero_smul, sub_zero]
        exact congrArg signedCellSum (funext fun k => by
          rw [ContinuousMap.comp_apply, hpend]) }
  refine ⟨Φ (cubeLift 0), σ, ξ', fun k => ?_, fun k => ?_, rfl, ?_⟩
  · show Φ (cubeLift ((stdSimplex.vertex 0 : stdSimplex ℝ (Fin 2)).1 1 • w k)) = _
    simp
  · rw [hend]
    refine ⟨stdSimplex.toClosedBallHomeomorph k.1 stdSimplex.barycenter, ?_, ?_⟩
    · show (stdSimplex.toClosedBall k.1 stdSimplex.barycenter : Fin k.1 → ℝ) ∈
        ball (0 : Fin k.1 → ℝ) 1
      rw [mem_ball_zero_iff, stdSimplex.norm_toClosedBall_lt_one_iff]
      intro i
      show 0 < ((Fintype.card (Fin (k.1 + 1)) : ℝ))⁻¹
      exact inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
    · show Φ (liftMap _ _ ((stdSimplex.toClosedBallHomeomorph k.1).symm
        (stdSimplex.toClosedBallHomeomorph k.1 stdSimplex.barycenter))) = _
      rw [Homeomorph.symm_apply_apply]
  -- both chains lie in the cube, so their difference is a boundary
  refine (EulerStructure.mk_eq_mk_iff ξ' ξ).2
    (EulerChain.isQuotient_zero_of_sub_mem_range rfl ?_) |>.symm
  obtain ⟨ζ, hζ⟩ := hchain
  let B : Set (Manifold.FlatTorus 3) := cubeChart cubeCentre '' ball 0 1
  let ψ : C(B, EuclideanSpace ℝ (Fin 3)) :=
    ⟨fun y => hchart.isEmbedding.toHomeomorph.symm
        ⟨y.1, image_subset_range _ _ y.2⟩,
      hchart.isEmbedding.toHomeomorph.symm.continuous.comp
        (continuous_subtype_val.subtype_mk _)⟩
  have hgψ : g.comp ψ = ⟨Subtype.val, continuous_subtype_val⟩ := ContinuousMap.ext fun y => by
    exact congrArg Subtype.val (hchart.isEmbedding.toHomeomorph.apply_symm_apply
      ⟨y.1, image_subset_range _ _ y.2⟩)
  let c := signedCellSum (fun k => simplexChain (radial (w k))) -
    ((singularChainMap ℤ ψ).f 1).hom ζ
  have hgc : ((singularChainMap ℤ g).f 1).hom c = ξ'.chain - ξ.chain := by
    rw [show c = _ - _ from rfl, map_sub]
    congr 1
    · refine (map_signedCellSum (X := Manifold.FlatTorus 3)
        ((singularChainMap ℤ g).f 1).hom.toAddMonoidHom _).trans
          (congrArg signedCellSum (funext fun k => ?_))
      rw [hpσ]
      exact map_simplexChain g (radial (w k))
    · rw [← hζ]
      refine Eq.trans ?_ (congrArg (fun f => ((singularChainMap ℤ f).f 1).hom ζ) hgψ)
      rw [singularChainMap_comp]
      rfl
  have hc : ((singularChainComplexB ℤ (EuclideanSpace ℝ (Fin 3))).d 1 0).hom c = 0 := by
    refine injective_singularChainMap ℤ (f := g) hchart.injective 0 ?_
    have h := congrArg (fun f => f.hom c) ((singularChainMap ℤ g).comm 1 0)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h
    rw [map_zero, ← h, hgc, map_sub]
    exact sub_eq_zero.2 (ξ'.d_chain.trans ξ.d_chain.symm)
  obtain ⟨v, hv⟩ := exists_d_eq_map_of_contractibleSpace g c hc
  exact ⟨v, hv.trans hgc⟩

end TorusKuhn.LiftedCell
