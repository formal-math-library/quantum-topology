/-
Maps to spaces of paths in an Eilenberg–MacLane space.
-/
import Canon.Lemmas.EilenbergMacLane.FundamentalClass
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Orbit.SphereValues
import Canon.Lemmas.HomotopyGroup.BasepointChange
import Canon.Lemmas.HomotopyGroup.BoxLoop
import Canon.Lemmas.HomotopyGroup.SphereSelfMap
import Canon.Lemmas.SingularCohomology.Chains
import Canon.Lemmas.SingularCohomology.SeparateChanges
import Canon.Lemmas.Topology.CubeGauge
import Canon.Lemmas.Topology.SweepFactor

/-!
# Paths in an Eilenberg–MacLane space

The fibre of a homotopy fibre of `f : B → K` over `b` is the space of the paths from `k₀` to `f b`.
A loop of dimension `m` in it sweeps out a map of the boundary of a cube of dimension `m + 2` to
`K`, which pulls every class of `K` back.  For `m ≠ 0` this defines a homomorphism on the homotopy
group, and for the fundamental class of a `K(A, m + 1)` it is injective.  If `A` is infinite cyclic,
then a map from a path connected space with cyclic `m`-th homotopy group to the space of paths is
bijective on this group as soon as one sphere in the source sweeps out an indivisible class.

## Main definitions and results

* `EilenbergMacLane.pathClass`: the homomorphism.
* `EilenbergMacLane.IsFundamentalClass.eq_one_of_pathClass_eq_zero`: it is injective.
* `EilenbergMacLane.IsFundamentalClass.bijective_piMap`,
  `EilenbergMacLane.IsFundamentalClass.bijective_piMap_of_sphere`: maps to the space of paths.
-/

open AlgebraicTopology DeltaGeneratedQuillen FibrewiseMap Metric unitInterval
open scoped Topology Topology.Homotopy

noncomputable section

namespace EilenbergMacLane

variable {B K : Type} [TopologicalSpace B] [TopologicalSpace K] {f : C(B, K)} {k₀ : K} {b : B}
  {A : Type} [AddCommGroup A] {m k : ℕ}

/-- Two loops with the same values at a point of the first face sweep out the same point. -/
theorem sweep_face_congr {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    {δ δ' : GenLoop (Fin m) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e}
    {w : Cube.boundary (Fin (m + 1 + 1))}
    (h : cubeTail w.1 0 = 1 → δ (cubeTail (cubeTail w.1)) = δ' (cubeTail (cubeTail w.1))) :
    sweep (face δ) w = sweep (face δ') w := by
  classical
  have key : ∀ s : Cube.boundary (Fin (m + 1)), s.1 = cubeTail w.1 → face δ s = face δ' s := by
    rintro ⟨s, hs⟩ rfl
    exact if_ctx_congr Iff.rfl h fun _ => rfl
  change sweepFun b (fun s => (face δ s).1) w.1 = sweepFun b (fun s => (face δ' s).1) w.1
  unfold sweepFun
  split_ifs with hw
  exacts [congrArg (fun z : {z : f.HomotopyFiberOver k₀ // z.1.2 = b} => z.1.1.1 (w.1 0))
    (key ⟨_, hw⟩ rfl), rfl, rfl]

section

open GenLoop

variable {P : Type*} [TopologicalSpace P] {e : P} {i : Fin m} {y : I^(Fin m)}

/-- The second half of a product does not depend on the first loop. -/
theorem transAt_eq (δ δ' δ'' : GenLoop (Fin m) P e) (hy : (1 / 2 : ℝ) < y i) :
    transAt i δ δ'' y = transAt i δ' δ'' y := by
  rw [transAt_apply, transAt_apply, if_neg hy.not_ge, if_neg hy.not_ge]

/-- A product with a pause in the middle does not depend on the second loop before its start. -/
theorem transAt_transAt_eq (δ δ' : GenLoop (Fin m) P e) (hy : (y i : ℝ) < 3 / 4) :
    transAt i δ (transAt i const δ') y = transAt i δ (transAt i const const) y := by
  rw [transAt_apply i δ, transAt_apply i δ]
  refine if_ctx_congr Iff.rfl (fun _ => rfl) fun h => ?_
  have h' : ((stretchPt i 1 y i : I) : ℝ) ≤ 1 / 2 := by
    rw [stretchPt, Function.update_self, coe_projI_of_mem] <;> linarith
  rw [transAt_apply, transAt_apply, if_pos h', if_pos h']

end

open GenLoop in
/-- The class of the map that a product sweeps out. -/
theorem map_sweep_transAt {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    (δ δ' : GenLoop (Fin m) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e) (i : Fin m)
    (x : singularCohomologyB ℤ K A k) :
    singularCohomologyB.map ℤ A k (sweep (face (transAt i δ (transAt i const δ')))) x +
        singularCohomologyB.map ℤ A k
          (sweep (face (transAt i (const (x := e)) (transAt i const const)))) x =
      singularCohomologyB.map ℤ A k (sweep (face (transAt i δ (transAt i const const)))) x +
        singularCohomologyB.map ℤ A k (sweep (face (transAt i const (transAt i const δ')))) x := by
  have hc : Continuous fun w : Cube.boundary (Fin (m + 1 + 1)) => cubeTail w.1 :=
    (continuous_cubeTail _).comp continuous_subtype_val
  have hi : Continuous fun w : Cube.boundary (Fin (m + 1 + 1)) =>
      ((cubeTail (cubeTail w.1) i : I) : ℝ) := continuous_subtype_val.comp
    ((continuous_apply i).comp ((continuous_cubeTail _).comp hc))
  have h0 : IsClosed {w : Cube.boundary (Fin (m + 1 + 1)) | cubeTail w.1 0 = 1} :=
    isClosed_eq ((continuous_apply 0).comp hc) continuous_const
  refine singularCohomologyB.map_add_map_of_openCover
    (U := ({w | cubeTail w.1 0 = 1} ∩ {w | 3 / 4 ≤ (cubeTail (cubeTail w.1) i : ℝ)})ᶜ)
    (V := ({w | cubeTail w.1 0 = 1} ∩ {w | (cubeTail (cubeTail w.1) i : ℝ) ≤ 1 / 2})ᶜ)
    (h0.inter (isClosed_le continuous_const hi)).isOpen_compl
    (h0.inter (isClosed_le hi continuous_const)).isOpen_compl ?_ ?_ ?_ ?_ ?_ x
  · rw [← Set.compl_inter, Set.compl_univ_iff]
    refine Set.eq_empty_of_forall_notMem fun w ⟨⟨_, h⟩, _, h'⟩ => ?_
    exact absurd (le_trans (α := ℝ) h h') (by norm_num)
  · exact fun w hw => sweep_face_congr fun h =>
      transAt_transAt_eq δ δ' (not_le.1 fun h' => hw ⟨h, h'⟩)
  · exact fun w hw => sweep_face_congr fun h =>
      transAt_transAt_eq const δ' (not_le.1 fun h' => hw ⟨h, h'⟩)
  · exact fun w hw => sweep_face_congr fun h => transAt_eq δ const _ (not_le.1 fun h' => hw ⟨h, h'⟩)
  · exact fun w hw => sweep_face_congr fun h => transAt_eq δ const _ (not_le.1 fun h' => hw ⟨h, h'⟩)

/-- The constant loop sweeps out a single path. -/
theorem sweep_face_const (e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b})
    (w : Cube.boundary (Fin (m + 1 + 1))) :
    sweep (face (GenLoop.const : GenLoop (Fin m) _ e)) w = e.1.1.1 (w.1 0) := by
  classical
  have he : ∀ s, face (GenLoop.const : GenLoop (Fin m) _ e) s = e := fun s => ite_self e
  rcases (mem_boundary_succ_iff w.1).1 w.2 with (h | h) | h
  · rw [sweep_zero h, h, e.1.2.1]
  · rw [sweep_one h, h, e.1.2.2, e.2]
  · rw [sweep_of_mem h, he]

variable (x : singularCohomologyB ℤ K A k)

/-- The class of the map that a loop of paths sweeps out. -/
def pathClass (e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}) :
    π_ m {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e →
      singularCohomologyB ℤ (Cube.boundary (Fin (m + 1 + 1))) A k :=
  Quotient.lift (fun δ => singularCohomologyB.map ℤ A k (sweep (face δ)) x) fun _ _ h => by
    rw [singularCohomologyB.map_eq_of_homotopic _ _ _ (homotopic_sweep (homotopic_face h))]

theorem pathClass_homotopyClass {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    (δ : GenLoop (Fin m) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e) :
    pathClass x e (GenLoop.homotopyClass δ) = singularCohomologyB.map ℤ A k (sweep (face δ)) x :=
  rfl

theorem pathClass_one (hk : k ≠ 0) (e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}) :
    pathClass x e (1 : π_ (m + 1) _ e) = 0 := by
  have h : sweep (face (GenLoop.const : GenLoop (Fin (m + 1)) _ e)) =
      (e.1.1.1.comp ⟨fun w => w 0, continuous_apply 0⟩ : C(I^(Fin (m + 1 + 1 + 1)), K)).comp
        ⟨Subtype.val, continuous_subtype_val⟩ :=
    ContinuousMap.ext fun w => sweep_face_const e w
  have : ContractibleSpace I := (convex_Icc 0 1).contractibleSpace ⟨0, by simp⟩
  have := subsingleton_singularCohomology_of_contractibleSpace ℤ I A hk
  rw [← GenLoop.homotopyClass_const, pathClass_homotopyClass, h, ContinuousMap.comp_assoc,
    singularCohomologyB.map_comp, LinearMap.comp_apply,
    Subsingleton.elim (singularCohomologyB.map ℤ A k e.1.1.1 x) 0, map_zero]

theorem pathClass_mul (hk : k ≠ 0) {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    (p q : π_ (m + 1) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e) :
    pathClass x e (p * q) = pathClass x e p + pathClass x e q := by
  induction p, q using Quotient.inductionOn₂ with
  | h δ δ' =>
    have h := map_sweep_transAt δ' δ 0 x
    simp only [← pathClass_homotopyClass, GenLoop.homotopyClass_transAt,
      GenLoop.homotopyClass_const, one_mul, mul_one, pathClass_one x hk, add_zero] at h
    exact h.trans (add_comm _ _)

theorem pathClass_zpow (hk : k ≠ 0) {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    (p : π_ (m + 1) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e) (n : ℤ) :
    pathClass x e (p ^ n) = n • pathClass x e p :=
  map_zpow (MonoidHom.mk' (fun p => Multiplicative.ofAdd (pathClass x e p))
    fun p q => congrArg Multiplicative.ofAdd (pathClass_mul x hk p q)) p n

/-- The boundary of a cube is a sphere. -/
theorem nonempty_boundary_homeomorph_sphere (n : ℕ) :
    Nonempty (Cube.boundary (Fin n) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  obtain ⟨e, he⟩ := Cube.exists_homeomorph_closedBall (N := Fin n)
    (EuclideanSpace.equiv (Fin n) ℝ).symm
  exact ⟨{
    toFun := fun x => ⟨e x, mem_sphere_zero_iff_norm.2 ((he x).1 x.2)⟩
    invFun := fun x => ⟨e.symm ⟨x, sphere_subset_closedBall x.2⟩, (he _).2 <| by
      rw [e.apply_symm_apply]
      exact mem_sphere_zero_iff_norm.1 x.2⟩
    left_inv := fun x => by simp
    right_inv := fun x => by simp
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }⟩

/-- Maps of the boundary of a cube to an Eilenberg–MacLane space are homotopic when they pull the
fundamental class back to one class. -/
theorem IsFundamentalClass.homotopic_of_boundary {n : ℕ} {ι : singularCohomologyB ℤ K A n}
    (hι : IsFundamentalClass ι) {g g' : C(Cube.boundary (Fin (n + 1)), K)}
    (h : singularCohomologyB.map ℤ A n g ι = singularCohomologyB.map ℤ A n g' ι) :
    g.Homotopic g' := by
  obtain ⟨e⟩ := nonempty_boundary_homeomorph_sphere (n + 1)
  let i : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, Cube.boundary (Fin (n + 1))) := e.symm
  have h' : (g.comp i).Homotopic (g'.comp i) := by
    refine hι.homotopic _ _ ?_
    rw [singularCohomologyB.map_comp, singularCohomologyB.map_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, h]
  let j : C(Cube.boundary (Fin (n + 1)), sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := e
  have he : ∀ g : C(Cube.boundary (Fin (n + 1)), K), (g.comp i).comp j = g := fun g =>
    ContinuousMap.ext fun x => congrArg g (e.symm_apply_apply x)
  have h'' := h'.comp (.refl j)
  rwa [he, he] at h''

/-- A loop of paths in an Eilenberg–MacLane space is null-homotopic if its class is zero. -/
theorem IsFundamentalClass.eq_one_of_pathClass_eq_zero {ι : singularCohomologyB ℤ K A (m + 1 + 1)}
    (hι : IsFundamentalClass ι) {e : {z : f.HomotopyFiberOver k₀ // z.1.2 = b}}
    {p : π_ (m + 1) {z : f.HomotopyFiberOver k₀ // z.1.2 = b} e} (h : pathClass ι e p = 0) :
    p = 1 := by
  induction p using Quotient.inductionOn with
  | h δ =>
    obtain ⟨H⟩ := hι.homotopic_of_boundary (g := sweep (face GenLoop.const)) (g' := sweep (face δ))
      ((pathClass_one ι (by omega) e).trans h.symm)
    obtain ⟨G, -, hG⟩ := exists_extension_of_boundary (m + 1 + 1 + 1)
      (e.1.1.1.comp ⟨fun w => w 0, continuous_apply 0⟩)
      (H.toContinuousMap.comp .prodSwap)
      fun w => (H.apply_zero w).trans (sweep_face_const e w)
    obtain ⟨l, hl⟩ := exists_extension_of_sweep (a := face δ)
      (G.comp ⟨fun w => (w, 1), by fun_prop⟩) fun w => (hG w 1).trans (H.apply_one w)
    exact Quotient.sound (homotopic_const_of_face l hl)

/-- The cohomology of the boundary of a cube is infinite cyclic in the highest dimension. -/
theorem exists_generator {n : ℕ} (hn : n ≠ 0) :
    ∃ γ : singularCohomologyB ℤ (Cube.boundary (Fin (n + 1))) ℤ n, ∀ c, ∃! r : ℤ, r • γ = c := by
  obtain ⟨e⟩ := nonempty_boundary_homeomorph_sphere (n + 1)
  obtain ⟨x, s, hx⟩ := exists_isSphereClass_sphere ℤ n
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv e.symm.toHomotopyEquiv
  obtain ⟨E⟩ := FarTopology.SkeinFloer.nonempty_equiv_of_isSphereClass hn hy
  have h (r : ℤ) : r • E.symm 1 = E.symm r := by rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨E.symm 1, fun c => ⟨E c, (h _).trans (E.symm_apply_apply c), fun r hr => ?_⟩⟩
  rw [← hr, h, E.apply_symm_apply]

section Bijective

variable {Q : Type} [TopologicalSpace Q] [PathConnectedSpace Q]
  {Θ : C(Q, {z : f.HomotopyFiberOver k₀ // z.1.2 = b})}

/-- The class of a map of the boundary of a cube is the class of a loop. -/
theorem exists_pathClass_piMap_eq (x : singularCohomologyB ℤ K A k)
    (a : C(Cube.boundary (Fin (m + 1)), Q)) (q : Q) :
    ∃ p : π_ m Q q, pathClass x (Θ q) (piMap Θ rfl m p) =
      singularCohomologyB.map ℤ A k (sweep (Θ.comp a)) x := by
  obtain ⟨δ, hδ⟩ := exists_homotopic_face q a
  have e : face (loopMap Θ (x := q) rfl m δ) = Θ.comp (face δ) :=
    ContinuousMap.ext fun s => (apply_ite Θ _ _ _).symm
  refine ⟨GenLoop.homotopyClass δ, ?_⟩
  rw [singularCohomologyB.map_eq_of_homotopic _ _ _
    (homotopic_sweep ((ContinuousMap.Homotopic.refl Θ).comp hδ)), ← e]
  rfl

/-- **A map to a space of paths in a `K(ℤ, n + 1)` is bijective on the `n`-th homotopy group** if
this group of the source is cyclic and some sphere in the source sweeps out a class that is not
divisible. -/
theorem IsFundamentalClass.bijective_piMap {ι : singularCohomologyB ℤ K ℤ (m + 1 + 1)}
    (hι : IsFundamentalClass ι) (a : C(Cube.boundary (Fin (m + 1 + 1)), Q))
    (ha : ∀ (n : ℤ) c, n • c = singularCohomologyB.map ℤ ℤ _ (sweep (Θ.comp a)) ι → IsUnit n)
    {q : Q} (hq : ∃ g : π_ (m + 1) Q q, ∀ z, ∃ n : ℤ, g ^ n = z) :
    Function.Bijective (piMap Θ (x := q) rfl (m + 1)) := by
  obtain ⟨γ, hγ⟩ := exists_generator (m + 1).succ_ne_zero
  obtain ⟨p, hp⟩ := exists_pathClass_piMap_eq (Θ := Θ) ι a q
  obtain ⟨r, hr, -⟩ := hγ (pathClass ι (Θ q) (piMap Θ rfl (m + 1) p))
  obtain ⟨r, rfl⟩ := ha r γ (hr.trans hp)
  have hφ : ∀ z (n : ℤ), pathClass ι (Θ q) (piMap Θ rfl (m + 1) (z ^ n)) =
      n • pathClass ι (Θ q) (piMap Θ rfl (m + 1) z) := fun z n => by
    rw [piMap_zpow, pathClass_zpow ι (by omega)]
  have hinj : ∀ z z' : π_ (m + 1) _ (Θ q), pathClass ι (Θ q) z = pathClass ι (Θ q) z' → z = z' :=
    fun z z' h => by
      rw [← mul_inv_eq_one]
      refine hι.eq_one_of_pathClass_eq_zero ?_
      rw [pathClass_mul ι (by omega), ← zpow_neg_one, pathClass_zpow ι (by omega), h, neg_one_smul,
        add_neg_cancel]
  refine ⟨fun z z' h => ?_, fun z => ?_⟩
  · obtain ⟨g, hg⟩ := hq
    obtain ⟨i, rfl⟩ := hg z
    obtain ⟨j, rfl⟩ := hg z'
    obtain ⟨k, rfl⟩ := hg p
    have h' := congrArg (fun z => k • pathClass ι (Θ q) z) h
    simp only [hφ, smul_comm k] at h' hr
    rw [← hr, smul_smul, smul_smul] at h'
    rw [r.isUnit.mul_right_cancel ((hγ _).unique rfl h'.symm).symm]
  · obtain ⟨n, hn, -⟩ := hγ (pathClass ι (Θ q) z)
    refine ⟨p ^ (n * r⁻¹.1), hinj _ _ ?_⟩
    rw [hφ, ← hr, smul_smul, mul_assoc, Units.inv_mul, mul_one, hn]

/-- **A map to a space of paths in a `K(ℤ, n + 1)` is bijective on the `n`-th homotopy group** if
this group of the source is cyclic and some map of the `n`-sphere to the source gives an indivisible
class: here `v` runs along the paths of the points of the sphere. -/
theorem IsFundamentalClass.bijective_piMap_of_sphere {ι : singularCohomologyB ℤ K ℤ (m + 1 + 1)}
    (hι : IsFundamentalClass ι) {S Y : Type} [TopologicalSpace S] [TopologicalSpace Y]
    (e : S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) (u : C(S, Q)) (h : C(Y, I))
    {g : Y → S} (hg : ContinuousOn g {y | h y ≠ 0 ∧ h y ≠ 1}) {v : C(Y, K)}
    (hv : ∀ y, v y = (Θ (u (g y))).1.1.1 (h y))
    (hdiv : ∀ (n : ℤ) c, n • c = singularCohomologyB.map ℤ ℤ _ v ι → IsUnit n) {q : Q}
    (hq : ∃ g : π_ (m + 1) Q q, ∀ z, ∃ n : ℤ, g ^ n = z) :
    Function.Bijective (piMap Θ (x := q) rfl (m + 1)) := by
  obtain ⟨e'⟩ := nonempty_boundary_homeomorph_sphere (m + 1 + 1)
  let E : S ≃ₜ Cube.boundary (Fin (m + 1 + 1)) := e.trans e'.symm
  let a : C(Cube.boundary (Fin (m + 1 + 1)), Q) := u.comp E.symm
  obtain ⟨κ, hκ⟩ := exists_comp_sweep_homotopic (Θ.comp a) h (g := fun y => E (g y))
    (E.continuous.comp_continuousOn hg) (v := v) fun y => (hv y).trans
      (congrArg (fun s => (Θ (u s)).1.1.1 (h y)) (E.symm_apply_apply (g y)).symm)
  refine hι.bijective_piMap a (fun n c hc => hdiv n (singularCohomologyB.map ℤ ℤ _ κ c) ?_) hq
  rw [← map_smul, hc, ← singularCohomologyB.map_eq_of_homotopic _ _ _ hκ,
    singularCohomologyB.map_comp, LinearMap.comp_apply]

end Bijective

end EilenbergMacLane
