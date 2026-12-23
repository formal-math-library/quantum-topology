/-
Path transports across the core of a tube.
-/
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.FundamentalGroup.SolidTorusFilling

/-!
# Path transports across the core of a tube

Let `ν : ℝ × ℂ → X` be a tube map in a space `X` (`FundamentalGroup.IsTubeMap`): its image is
an open solid torus with core the circle `s ↦ ν (s, 0)`, and the loop
`t ↦ ν (0, e^{2πit})` is its meridian.  A path transport on the complement of the core which
is trivial on the meridian is the restriction of a path transport on the whole space.  This is
the theorem of Seifert and van Kampen for the filling of a solid torus
(`FundamentalGroup.exists_monoidHom_comp_map_eq_of_tube`) in the language of the fundamental
groupoid: no base point is chosen, and nothing has to be connected.

The statement is also given relative to a subset: for an open set `S` inside a set `T` that
contains the tube, with `T \ S` the core, a transport on `S` trivial on the meridian extends to
`T`.  In this form several disjoint cores are removed one after the other.

## Main definitions and results

* `PathTransport.along`: the value of a path transport along a continuous map of the interval.
* `PathTransport.along_square`: the square relation.
* `PathTransport.mul`: the product of two path transports with values in a commutative group.
* `PathTransport.exists_comap_val_eq_of_isTubeMap`: a transport on the complement of the core
  of a tube which is trivial on the meridian extends over the core.
* `PathTransport.exists_comap_inclusion_eq_of_isTubeMap`: the relative form.
* `PathTransport.comap_inclusion_toFun_meridian`: conversely, a transport which extends over
  the core is trivial on every meridian circle.
* `PathTransport.exists_comap_val_eq_of_tubes`, `PathTransport.exists_comap_val_eq_of_tubes_of_eq`:
  finitely many disjoint tubes.
* `PathTransport.toFun_meridianPath_eq_neg_one_iff`: a transport with values in `{1, -1}` is `-1`
  on the meridian exactly if it does not extend over the core.
* `PathTransport.exists_comap_inclusion_eq_mul`: the product of two transports with values in
  `{1, -1}` which do not extend over the core extends over the core.
-/

open Set unitInterval FundamentalGroup

universe u v

namespace PathTransport

variable {X : Type u} [TopologicalSpace X] {G : Type v} [Group G]

section Along

variable (τ : PathTransport X G)

/-- The value of a path transport along a continuous map of the unit interval, seen as a path
from its first to its last point. -/
def along (f : C(I, X)) : G :=
  τ.toFun (⟨f, rfl, rfl⟩ : Path (f 0) (f 1))

/-- The value along a map of the interval is the transport of any path with the same points. -/
theorem along_eq (f : C(I, X)) {a b : X} (p : Path a b) (h : ∀ t, f t = p t) :
    τ.along f = τ.toFun p :=
  τ.toFun_congr _ p h

/-- The value along a map of the interval depends only on the points of the map. -/
theorem along_congr {f g : C(I, X)} (h : ∀ t, f t = g t) : τ.along f = τ.along g :=
  τ.toFun_congr _ _ h

/-- The value along a constant map is trivial. -/
theorem along_const (f : C(I, X)) (x : X) (h : ∀ t, f t = x) : τ.along f = 1 := by
  rw [τ.along_eq f (Path.refl x) h, τ.map_refl]

/-- **The square relation.**  For a continuous map `K` of the square, the value along the lower
edge times the value along the right edge is the value along the left edge times the value
along the upper edge. -/
theorem along_square (K : C(I × I, X)) :
    τ.along ⟨fun s => K (s, 0), by fun_prop⟩ * τ.along ⟨fun r => K (1, r), by fun_prop⟩ =
      τ.along ⟨fun r => K (0, r), by fun_prop⟩ * τ.along ⟨fun s => K (s, 1), by fun_prop⟩ := by
  unfold along
  rw [← τ.map_trans, ← τ.map_trans]
  exact τ.map_homotopic (Path.Homotopic.trans_of_square K _ _ _ _ (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) fun _ => rfl)

end Along

/-- The product of two path transports with values in a commutative group: the transport of a
path is the product of its two transports. -/
def mul {A : Type v} [CommGroup A] (τ τ' : PathTransport X A) : PathTransport X A where
  toFun γ := τ.toFun γ * τ'.toFun γ
  map_trans γ γ' := by rw [τ.map_trans, τ'.map_trans, mul_mul_mul_comm]
  map_homotopic hγ := by rw [τ.map_homotopic hγ, τ'.map_homotopic hγ]

/-- The product of two path transports, on a path. -/
theorem mul_toFun {A : Type v} [CommGroup A] (τ τ' : PathTransport X A) {x y : X}
    (γ : Path x y) : (τ.mul τ').toFun γ = τ.toFun γ * τ'.toFun γ :=
  rfl

section Tube

variable {ν : ℝ × ℂ → X}

/-- The radial path of a tube map: from the point of the parallel torus with the circle
coordinate of `v` to the point with disc coordinate `e^z`, along `r ↦ e^{rz}`. -/
noncomputable def ray (h : IsTubeMap ν) (v : range ν) (z : ℂ) :
    C(I, ↥(range fun s : ℝ => ν (s, 0))ᶜ) where
  toFun r := ⟨IsTubeMap.setDisc ν (v, Complex.exp ((r : ℝ) * z)),
    h.setDisc_notMem_core v (Complex.exp_ne_zero _)⟩
  continuous_toFun := Continuous.subtype_mk (h.continuous_setDisc.comp (by fun_prop)) _

variable (h : IsTubeMap ν) (τ : PathTransport ↥(range fun s : ℝ => ν (s, 0))ᶜ G)
  {b : ↥(range fun s : ℝ => ν (s, 0))ᶜ} (μ : Path b b)
  (hμ : ∀ s : I, (μ s : X) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I)))
  (hτ : τ.toFun μ = 1)

include hμ hτ in
/-- A transport that is trivial on the meridian of a tube is trivial on the meridian circle
through every point of the parallel torus. -/
theorem along_ray_two_pi (v : range ν) : τ.along (ray h v (2 * Real.pi * Complex.I)) = 1 := by
  obtain ⟨q, rfl⟩ := h.isOpenQuotientMap_rangeMap.surjective v
  let K : C(I × I, ↥(range fun s : ℝ => ν (s, 0))ᶜ) :=
    ⟨fun x => ⟨ν ((x.1 : ℝ) * q.1, Complex.exp ((x.2 : ℝ) * (2 * Real.pi * Complex.I))),
      h.apply_mem_compl_core _ (Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _⟩
  have key := τ.along_square K
  have hright : τ.along ⟨fun r => K (1, r), by fun_prop⟩ =
      τ.along (ray h (IsTubeMap.rangeMap ν q) (2 * Real.pi * Complex.I)) := by
    refine τ.along_congr fun r => Subtype.ext ?_
    show ν (((1 : I) : ℝ) * q.1, _) = IsTubeMap.setDisc ν (IsTubeMap.rangeMap ν q, _)
    rw [h.setDisc_rangeMap, Icc.coe_one, one_mul]
  have hleft : τ.along ⟨fun r => K (0, r), by fun_prop⟩ = 1 := by
    rw [τ.along_eq _ μ, hτ]
    intro r
    refine Subtype.ext ?_
    show ν (((0 : I) : ℝ) * q.1, _) = (μ r : X)
    rw [hμ, Icc.coe_zero, zero_mul]
    congr 2
    ring_nf
  have htop : τ.along ⟨fun s => K (s, 1), by fun_prop⟩ =
      τ.along ⟨fun s => K (s, 0), by fun_prop⟩ := by
    refine τ.along_congr fun s => Subtype.ext ?_
    show ν (_, Complex.exp (((1 : I) : ℝ) * (2 * Real.pi * Complex.I))) =
      ν (_, Complex.exp (((0 : I) : ℝ) * (2 * Real.pi * Complex.I)))
    rw [Icc.coe_one, Icc.coe_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul, zero_mul,
      Complex.exp_two_pi_mul_I, Complex.exp_zero]
  rw [hright, hleft, htop, one_mul] at key
  exact mul_eq_left.mp key

include hμ hτ in
/-- The value of a transport trivial on the meridian along a radial path does not change when
`2πi` is added to the logarithm of the end point. -/
theorem along_ray_add_two_pi (v : range ν) (z : ℂ) :
    τ.along (ray h v (z + 2 * Real.pi * Complex.I)) = τ.along (ray h v z) := by
  let K : C(I × I, ↥(range fun s : ℝ => ν (s, 0))ᶜ) :=
    ⟨fun x => ⟨IsTubeMap.setDisc ν (v, Complex.exp ((x.1 : ℝ) * z +
        (((x.1 : ℝ) + (x.2 : ℝ) - (x.1 : ℝ) * (x.2 : ℝ) : ℝ) : ℂ) * (2 * Real.pi * Complex.I))),
      h.setDisc_notMem_core v (Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk (h.continuous_setDisc.comp (by fun_prop)) _⟩
  have key := τ.along_square K
  have hbot : τ.along ⟨fun s => K (s, 0), by fun_prop⟩ =
      τ.along (ray h v (z + 2 * Real.pi * Complex.I)) := by
    refine τ.along_congr fun s => Subtype.ext ?_
    show IsTubeMap.setDisc ν (v, _) = IsTubeMap.setDisc ν (v, _)
    congr 2
    rw [Icc.coe_zero, mul_zero, add_zero, sub_zero]
    ring_nf
  have hright : τ.along ⟨fun r => K (1, r), by fun_prop⟩ = 1 := by
    refine τ.along_const _ ⟨IsTubeMap.setDisc ν (v, Complex.exp (z + 2 * Real.pi * Complex.I)),
      h.setDisc_notMem_core v (Complex.exp_ne_zero _)⟩ fun r => Subtype.ext ?_
    show IsTubeMap.setDisc ν (v, _) = IsTubeMap.setDisc ν (v, _)
    congr 2
    rw [Icc.coe_one, one_mul, add_sub_cancel_right, Complex.ofReal_one, one_mul, one_mul]
  have hleft : τ.along ⟨fun r => K (0, r), by fun_prop⟩ = 1 := by
    rw [← along_ray_two_pi h τ μ hμ hτ v]
    refine τ.along_congr fun r => Subtype.ext ?_
    show IsTubeMap.setDisc ν (v, _) = IsTubeMap.setDisc ν (v, _)
    congr 2
    rw [Icc.coe_zero, zero_mul, zero_add, sub_zero, Complex.ofReal_zero, zero_mul, zero_add]
  have htop : τ.along ⟨fun s => K (s, 1), by fun_prop⟩ = τ.along (ray h v z) := by
    refine τ.along_congr fun s => Subtype.ext ?_
    show IsTubeMap.setDisc ν (v, _) = IsTubeMap.setDisc ν (v, _)
    congr 1
    rw [Icc.coe_one, mul_one, add_sub_cancel_left, Complex.ofReal_one, one_mul, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one]
  rw [hbot, hright, hleft, htop, mul_one, one_mul] at key
  exact key

include hμ hτ in
/-- The value of a transport trivial on the meridian along a radial path depends only on the end
point of the path. -/
theorem along_ray_eq_of_exp_eq (v : range ν) {z z' : ℂ} (hz : Complex.exp z = Complex.exp z') :
    τ.along (ray h v z) = τ.along (ray h v z') := by
  obtain ⟨n, rfl⟩ := Complex.exp_eq_exp_iff_exists_int.1 hz
  induction n using Int.induction_on with
  | zero => rw [Int.cast_zero, zero_mul, add_zero]
  | succ n ih =>
    have e : z' + ((n + 1 : ℕ) : ℤ) * (2 * Real.pi * Complex.I) =
        z' + (n : ℤ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [show ((n : ℤ) + 1 : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, e,
      along_ray_add_two_pi h τ μ hμ hτ]
    exact ih (by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])
  | pred n ih =>
    have e : z' + ((-(n : ℤ) - 1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + 2 * Real.pi * Complex.I =
        z' + ((-(n : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [← along_ray_add_two_pi h τ μ hμ hτ, e]
    exact ih (by rw [Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])

/-- The value of a transport along the radial path from the parallel torus to a point of the
tube, taken along the principal logarithm of the disc coordinate of the point. -/
noncomputable def rayValue (v : range ν) : G :=
  τ.along (ray h v (Complex.log (IsTubeMap.discCoord ν v)))

include hμ hτ in
/-- On the paths of the tube off the core, a transport trivial on the meridian is the gauge
transform, by the values along the radial paths, of its pull-back along the projection of the
tube onto the parallel torus. -/
theorem toFun_subtypeMk_eq {a c : X} (p : Path a c)
    (hp : ∀ t, p t ∈ (range fun s : ℝ => ν (s, 0))ᶜ) (hp' : ∀ t, p t ∈ range ν) :
    τ.toFun (p.subtypeMk hp) =
      ((τ.comap h.toParallel).gauge (rayValue h τ)).toFun (p.subtypeMk hp') := by
  have : ContractibleSpace I := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, by simp⟩
  have : LocallyPathConnectedSpace I := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  set pV := p.subtypeMk hp' with hpV
  have hw : Continuous fun t : I => IsTubeMap.discCoord ν (pV t) :=
    h.continuous_discCoord.comp pV.continuous
  have hw0 : ∀ t : I, IsTubeMap.discCoord ν (pV t) ≠ 0 := fun t =>
    h.discCoord_ne_zero _ (hp t)
  obtain ⟨z, hz, hzw⟩ := CircleLog.exists_continuous_log _ hw hw0
  let K : C(I × I, ↥(range fun s : ℝ => ν (s, 0))ᶜ) :=
    ⟨fun x => ⟨IsTubeMap.setDisc ν (pV x.1, Complex.exp ((x.2 : ℝ) * z x.1)),
      h.setDisc_notMem_core _ (Complex.exp_ne_zero _)⟩,
      Continuous.subtype_mk (h.continuous_setDisc.comp
        ((pV.continuous.comp continuous_fst).prodMk (by fun_prop))) _⟩
  have key := τ.along_square K
  have hbot : τ.along ⟨fun s => K (s, 0), by fun_prop⟩ =
      τ.toFun (pV.map h.toParallel.continuous) := by
    refine τ.along_eq _ _ fun s => Subtype.ext ?_
    show IsTubeMap.setDisc ν (pV s, Complex.exp (((0 : I) : ℝ) * z s)) =
      IsTubeMap.setDisc ν (pV s, 1)
    rw [Icc.coe_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have hside : ∀ t : I, τ.along ⟨fun r => K (t, r), by fun_prop⟩ = rayValue h τ (pV t) := by
    intro t
    rw [rayValue, ← along_ray_eq_of_exp_eq h τ μ hμ hτ (pV t) (z := z t)
      (by rw [hzw, Complex.exp_log (hw0 t)])]
    exact τ.along_congr fun r => rfl
  have htop : τ.along ⟨fun s => K (s, 1), by fun_prop⟩ = τ.toFun (p.subtypeMk hp) := by
    refine τ.along_eq _ _ fun s => Subtype.ext ?_
    show IsTubeMap.setDisc ν (pV s, Complex.exp (((1 : I) : ℝ) * z s)) = p s
    rw [Icc.coe_one, Complex.ofReal_one, one_mul, hzw, h.setDisc_discCoord]
    rfl
  rw [hbot, hside 1, hside 0, htop] at key
  rw [gauge_toFun]
  have e0 : pV 0 = ⟨a, by simpa using hp' 0⟩ := pV.source
  have e1 : pV 1 = ⟨c, by simpa using hp' 1⟩ := pV.target
  rw [e0, e1] at key
  show _ = _ * τ.toFun (pV.map h.toParallel.continuous) * _
  rw [mul_assoc, key, inv_mul_cancel_left]

/-- **A path transport trivial on the meridian extends over the core of a tube.**  Let `ν` be a
tube map in a space `X` with closed core.  Every path transport on the complement of the core
which is trivial on the meridian `t ↦ ν (0, e^{2πit})` is the restriction of a path transport on
`X`. -/
theorem exists_comap_val_eq_of_isTubeMap (hcl : IsClosed (range fun s : ℝ => ν (s, 0)))
    (h : IsTubeMap ν) (τ : PathTransport ↥(range fun s : ℝ => ν (s, 0))ᶜ G)
    {b : ↥(range fun s : ℝ => ν (s, 0))ᶜ} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : X) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hτ : τ.toFun μ = 1) :
    ∃ ρ : PathTransport X G, ρ.comap ⟨Subtype.val, continuous_subtype_val⟩ = τ := by
  obtain ⟨ρ, ⟨h1, -⟩, -⟩ := existsUnique_of_isOpen_union hcl.isOpen_compl
    h.isOpenMap.isOpen_range (IsTubeMap.compl_core_union_range ν) τ
    ((τ.comap h.toParallel).gauge (rayValue h τ))
    (fun p hp hp' => toFun_subtypeMk_eq h τ μ hμ hτ p hp hp')
  exact ⟨ρ, h1⟩

/-- **A path transport trivial on the meridian extends over the core of a tube**, relative form.
Let `ν` be a tube map in a space `X`, let `T` be a set containing the tube and `S` an open set
inside `T` such that `T \ S` is the core of the tube.  Every path transport on `S` which is
trivial on the meridian `t ↦ ν (0, e^{2πit})` is the restriction of a path transport on `T`. -/
theorem exists_comap_inclusion_eq_of_isTubeMap (h : IsTubeMap ν) {S T : Set X} (hS : IsOpen S)
    (hST : S ⊆ T) (hrange : range ν ⊆ T) (hcore : T \ S = range fun s : ℝ => ν (s, 0))
    (τ : PathTransport ↥S G) {b : ↥S} (μ : Path b b)
    (hμ : ∀ s : I, (μ s : X) = ν (0, Complex.exp (2 * Real.pi * s * Complex.I)))
    (hτ : τ.toFun μ = 1) :
    ∃ ρ : PathTransport ↥T G, ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ := by
  -- the tube map as a tube map in `T`
  let ν' : ℝ × ℂ → ↥T := fun q => ⟨ν q, hrange (mem_range_self q)⟩
  have h' : IsTubeMap ν' :=
    ⟨h.continuous.subtype_mk _, h.isOpenMap.subtype_mk _,
      fun s w => Subtype.ext (h.periodic s w),
      fun s s' w w' e => h.injective s s' w w' (congrArg Subtype.val e)⟩
  have hmem : ∀ x : ↥T, x ∈ (range fun s : ℝ => ν' (s, 0)) ↔ (x : X) ∉ S := by
    intro x
    constructor
    · rintro ⟨s, rfl⟩
      have hs : ν (s, 0) ∈ T \ S := by
        rw [hcore]
        exact mem_range_self s
      exact hs.2
    · intro hx
      have hx' : (x : X) ∈ T \ S := ⟨x.2, hx⟩
      rw [hcore] at hx'
      obtain ⟨s, hs⟩ := hx'
      exact ⟨s, Subtype.ext hs⟩
  have hcl' : IsClosed (range fun s : ℝ => ν' (s, 0)) := by
    have e : (range fun s : ℝ => ν' (s, 0)) = Subtype.val ⁻¹' Sᶜ := by
      ext x
      exact hmem x
    rw [e]
    exact hS.isClosed_compl.preimage continuous_subtype_val
  -- the complement of the core in `T` is `S`
  let j : C(↥(range fun s : ℝ => ν' (s, 0))ᶜ, ↥S) :=
    ⟨fun x => ⟨x.1.1, by_contra fun hx => x.2 ((hmem x.1).2 hx)⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _⟩
  let i : C(↥S, ↥(range fun s : ℝ => ν' (s, 0))ᶜ) :=
    ⟨fun x => ⟨⟨x.1, hST x.2⟩, fun hx => (hmem _).1 hx x.2⟩,
      Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _⟩
  have hτ' : (τ.comap j).toFun (μ.map i.continuous) = 1 := by
    rw [← hτ]
    exact τ.toFun_congr _ _ fun t => rfl
  obtain ⟨ρ, hρ⟩ := exists_comap_val_eq_of_isTubeMap hcl' h' (τ.comap j) (μ.map i.continuous)
    (fun s => Subtype.ext (hμ s)) hτ'
  refine ⟨ρ, ext' fun {x y} γ => ?_⟩
  have e := congrArg (fun θ : PathTransport _ G => θ.toFun (γ.map i.continuous)) hρ
  have e1 : (ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩).toFun γ =
      (ρ.comap ⟨Subtype.val, continuous_subtype_val⟩).toFun (γ.map i.continuous) :=
    ρ.toFun_congr _ _ fun t => rfl
  have e2 : (τ.comap j).toFun (γ.map i.continuous) = τ.toFun γ :=
    τ.toFun_congr _ _ fun t => rfl
  rw [e1, ← e2]
  exact e

/-- **A path transport that extends over the core of a tube is trivial on the meridians.**  Let
`ν` be a tube map in a space `X` and let `S` be a subset of a set `T` that contains the tube.
The restriction to `S` of a path transport on `T` is trivial on every loop of `S` that runs
once around a meridian circle `t ↦ ν (s₀, w₀ e^{2πit})` of the tube. -/
theorem comap_inclusion_toFun_meridian (h : IsTubeMap ν) {S T : Set X} (hST : S ⊆ T)
    (hrange : range ν ⊆ T) (ρ : PathTransport ↥T G) {b : ↥S} (μ : Path b b) (s₀ : ℝ) (w₀ : ℂ)
    (hμ : ∀ s : I, (μ s : X) = ν (s₀, w₀ * Complex.exp (2 * Real.pi * s * Complex.I))) :
    (ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩).toFun μ = 1 := by
  have hb : (b : X) = ν (s₀, w₀) := by
    have h0 := hμ 0
    rw [μ.source, Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      mul_one] at h0
    exact h0
  let K : C(I × I, ↥T) :=
    ⟨fun x => ⟨ν (s₀, w₀ * ((1 - ((x.2 : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * ((x.1 : ℝ) : ℂ) * Complex.I) + ((x.2 : ℝ) : ℂ))),
      hrange (mem_range_self _)⟩,
      Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _⟩
  have hhom : (μ.map (continuous_inclusion hST)).Homotopic (Path.refl (inclusion hST b)) := by
    refine Path.Homotopic.of_square_const K (fun t => Subtype.ext ?_) (fun t => Subtype.ext ?_)
      (fun r => Subtype.ext ?_) fun r => Subtype.ext ?_
    · show ν (s₀, w₀ * ((1 - (((0 : I) : ℝ) : ℂ)) * _ + (((0 : I) : ℝ) : ℂ))) = (μ t : X)
      rw [hμ, Icc.coe_zero, Complex.ofReal_zero, sub_zero, one_mul, add_zero]
    · show ν (s₀, w₀ * ((1 - (((1 : I) : ℝ) : ℂ)) * _ + (((1 : I) : ℝ) : ℂ))) = (b : X)
      rw [hb, Icc.coe_one, Complex.ofReal_one, sub_self, zero_mul, zero_add, mul_one]
    · show ν (s₀, w₀ * ((1 - ((r : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ))) = (b : X)
      rw [hb, Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
        sub_add_cancel, mul_one]
    · show ν (s₀, w₀ * ((1 - ((r : ℝ) : ℂ)) *
        Complex.exp (2 * Real.pi * (((1 : I) : ℝ) : ℂ) * Complex.I) + ((r : ℝ) : ℂ))) = (b : X)
      rw [hb, Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I, mul_one,
        sub_add_cancel, mul_one]
  show ρ.toFun (μ.map (continuous_inclusion hST)) = 1
  rw [ρ.map_homotopic hhom, ρ.map_refl]

end Tube

section Tubes

variable {n : ℕ} {ν : Fin n → ℝ × ℂ → X}

/-- **A path transport trivial on the meridians extends over the cores of finitely many disjoint
tubes.**  Let `ν i`, `i : Fin n`, be tube maps in a space `X` with pairwise disjoint images and
closed cores.  Every path transport on the complement of the cores which is trivial on the
meridian `t ↦ ν i (0, e^{2πit})` of every tube is the restriction of a path transport on `X`. -/
theorem exists_comap_val_eq_of_tubes (h : ∀ i, IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hcl : ∀ i, IsClosed (range fun s : ℝ => ν i (s, 0)))
    (τ : PathTransport ↥(⋃ i, range fun s : ℝ => ν i (s, 0))ᶜ G)
    (hτ : ∀ i, ∃ (b : ↥(⋃ i, range fun s : ℝ => ν i (s, 0))ᶜ) (μ : Path b b),
      (∀ s : I, (μ s : X) = ν i (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
        τ.toFun μ = 1) :
    ∃ ρ : PathTransport X G, ρ.comap ⟨Subtype.val, continuous_subtype_val⟩ = τ := by
  -- the complement of the cores with index at least `k`
  let T : ℕ → Set X := fun k => (⋃ i : Fin n, ⋃ _ : k ≤ i.val, range fun s : ℝ => ν i (s, 0))ᶜ
  have hcore : ∀ i, (range fun s : ℝ => ν i (s, 0)) ⊆ range (ν i) := by
    rintro i _ ⟨s, rfl⟩
    exact mem_range_self _
  have hT0 : ∀ k, (⋃ i, range fun s : ℝ => ν i (s, 0))ᶜ ⊆ T k := by
    intro k x hx hx'
    simp only [mem_iUnion] at hx'
    obtain ⟨i, -, hi⟩ := hx'
    exact hx (mem_iUnion.2 ⟨i, hi⟩)
  have hTmono : ∀ k, T k ⊆ T (k + 1) := by
    intro k x hx hx'
    simp only [mem_iUnion] at hx'
    obtain ⟨i, hk, hi⟩ := hx'
    exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨by omega, hi⟩⟩)
  have hTopen : ∀ k, IsOpen (T k) := fun k =>
    (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hcl i).isOpen_compl
  have key : ∀ k, k ≤ n → ∃ ρ : PathTransport ↥(T k) G,
      ρ.comap ⟨inclusion (hT0 k), continuous_inclusion (hT0 k)⟩ = τ := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : T 0 ⊆ (⋃ i, range fun s : ℝ => ν i (s, 0))ᶜ := by
        intro x hx hx'
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        exact hx (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨Nat.zero_le _, hi⟩⟩)
      exact ⟨τ.comap ⟨inclusion h0, continuous_inclusion h0⟩,
        ext' fun γ => τ.toFun_congr _ _ fun t => rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨ρ, hρ⟩ := ih (by omega)
      obtain ⟨b, μ, hμ, hμ1⟩ := hτ ⟨k, hk⟩
      have hrange : range (ν ⟨k, hk⟩) ⊆ T (k + 1) := by
        intro x hx hx'
        simp only [mem_iUnion] at hx'
        obtain ⟨i, hi, hxi⟩ := hx'
        have hne : (⟨k, hk⟩ : Fin n) ≠ i := by
          intro e
          rw [← e] at hi
          simp at hi
        exact Set.disjoint_left.1 (hd hne) hx (hcore i hxi)
      have hdiff : T (k + 1) \ T k = range fun s : ℝ => ν ⟨k, hk⟩ (s, 0) := by
        ext x
        constructor
        · rintro ⟨hx1, hx0⟩
          have hx0' : x ∈ ⋃ i : Fin n, ⋃ _ : k ≤ i.val, range fun s : ℝ => ν i (s, 0) :=
            not_not.1 hx0
          simp only [mem_iUnion] at hx0'
          obtain ⟨i, hi, hxi⟩ := hx0'
          have hik : i = ⟨k, hk⟩ := by
            by_contra hne
            refine hx1 (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨?_, hxi⟩⟩)
            have : i.val ≠ k := fun e => hne (Fin.ext e)
            omega
          rw [← hik]
          exact hxi
        · intro hx
          refine ⟨hrange (hcore _ hx), fun hx0 => hx0 ?_⟩
          exact mem_iUnion.2 ⟨⟨k, hk⟩, mem_iUnion.2 ⟨le_refl k, hx⟩⟩
      have hμρ : ρ.toFun (μ.map (continuous_inclusion (hT0 k))) = 1 := by
        rw [← hμ1, ← hρ]
        rfl
      obtain ⟨ρ', hρ'⟩ := exists_comap_inclusion_eq_of_isTubeMap (h ⟨k, hk⟩) (hTopen k)
        (hTmono k) hrange hdiff ρ (μ.map (continuous_inclusion (hT0 k))) (fun s => hμ s) hμρ
      refine ⟨ρ', ext' fun {x y} γ => ?_⟩
      have e1 := congrArg
        (fun θ : PathTransport _ G => θ.toFun (γ.map (continuous_inclusion (hT0 k)))) hρ'
      have e2 := congrArg (fun θ : PathTransport _ G => θ.toFun γ) hρ
      rw [← e2]
      refine Eq.trans ?_ e1
      exact ρ'.toFun_congr _ _ fun t => rfl
  obtain ⟨ρ, hρ⟩ := key n le_rfl
  have hTn : ∀ x : X, x ∈ T n := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨i, hi, -⟩ := hx
    exact absurd i.isLt (by omega)
  refine ⟨ρ.comap ⟨fun x => ⟨x, hTn x⟩, Continuous.subtype_mk continuous_id _⟩,
    ext' fun {x y} γ => ?_⟩
  have e := congrArg (fun θ : PathTransport _ G => θ.toFun γ) hρ
  rw [← e]
  exact ρ.toFun_congr _ _ fun t => rfl

/-- **A path transport trivial on the meridians extends over the cores of finitely many disjoint
tubes**, with the union of the cores given as a set `C`. -/
theorem exists_comap_val_eq_of_tubes_of_eq {C : Set X}
    (hC : C = ⋃ i, range fun s : ℝ => ν i (s, 0)) (h : ∀ i, IsTubeMap (ν i))
    (hd : Pairwise fun i j => Disjoint (range (ν i)) (range (ν j)))
    (hcl : ∀ i, IsClosed (range fun s : ℝ => ν i (s, 0))) (τ : PathTransport ↥Cᶜ G)
    (hτ : ∀ i, ∃ (b : ↥Cᶜ) (μ : Path b b),
      (∀ s : I, (μ s : X) = ν i (0, Complex.exp (2 * Real.pi * s * Complex.I))) ∧
        τ.toFun μ = 1) :
    ∃ ρ : PathTransport X G, ρ.comap ⟨Subtype.val, continuous_subtype_val⟩ = τ := by
  subst hC
  exact exists_comap_val_eq_of_tubes h hd hcl τ hτ

end Tubes

section Units

variable {ν : ℝ × ℂ → X}

/-- The meridian `t ↦ ν (0, e^{2πit})` of a tube map, as a loop in a set `S` that contains the
points of the tube off the core. -/
noncomputable def meridianPath (h : IsTubeMap ν) {S : Set X}
    (hS : ∀ s : ℝ, ∀ w : ℂ, w ≠ 0 → ν (s, w) ∈ S) :
    Path (⟨ν (0, 1), hS 0 1 one_ne_zero⟩ : ↥S) ⟨ν (0, 1), hS 0 1 one_ne_zero⟩ where
  toFun t := ⟨ν (0, Complex.exp (2 * Real.pi * t * Complex.I)), hS 0 _ (Complex.exp_ne_zero _)⟩
  continuous_toFun := Continuous.subtype_mk (h.continuous.comp (by fun_prop)) _
  source' := by
    apply Subtype.ext
    show ν (0, Complex.exp (2 * Real.pi * (((0 : I) : ℝ) : ℂ) * Complex.I)) = ν (0, 1)
    rw [Icc.coe_zero, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero]
  target' := by
    apply Subtype.ext
    show ν (0, Complex.exp (2 * Real.pi * (((1 : I) : ℝ) : ℂ) * Complex.I)) = ν (0, 1)
    rw [Icc.coe_one, Complex.ofReal_one, mul_one, Complex.exp_two_pi_mul_I]

/-- The points of the meridian of a tube map. -/
theorem coe_meridianPath (h : IsTubeMap ν) {S : Set X}
    (hS : ∀ s : ℝ, ∀ w : ℂ, w ≠ 0 → ν (s, w) ∈ S) (t : I) :
    (meridianPath h hS t : X) = ν (0, Complex.exp (2 * Real.pi * t * Complex.I)) :=
  rfl

/-- If `T \ S` is the core of a tube inside `T`, the points of the tube off the core lie in
`S`. -/
theorem mem_of_diff_eq_core {S T : Set X} (h : IsTubeMap ν) (hrange : range ν ⊆ T)
    (hcore : T \ S = range fun s : ℝ => ν (s, 0)) (s : ℝ) (w : ℂ) (hw : w ≠ 0) : ν (s, w) ∈ S := by
  by_contra hx
  have hx' : ν (s, w) ∈ T \ S := ⟨hrange (mem_range_self _), hx⟩
  rw [hcore] at hx'
  exact h.apply_mem_compl_core s hw hx'

/-- **A transport with values in `{1, -1}` is `-1` on the meridian of a tube exactly if it does
not extend over the core.**  Let `ν` be a tube map in a space `X`, `T` a set containing the tube
and `S` an open set inside `T` such that `T \ S` is the core of the tube. -/
theorem toFun_meridianPath_eq_neg_one_iff (h : IsTubeMap ν) {S T : Set X} (hS : IsOpen S)
    (hST : S ⊆ T) (hrange : range ν ⊆ T) (hcore : T \ S = range fun s : ℝ => ν (s, 0))
    (τ : PathTransport ↥S ℤˣ) :
    τ.toFun (meridianPath h (mem_of_diff_eq_core h hrange hcore)) = -1 ↔
      ¬∃ ρ : PathTransport ↥T ℤˣ, ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ := by
  constructor
  · rintro hm ⟨ρ, rfl⟩
    rw [comap_inclusion_toFun_meridian h hST hrange ρ _ 0 1 fun s => by
      rw [coe_meridianPath, one_mul]] at hm
    exact absurd hm (by decide)
  · intro hno
    rcases Int.units_eq_one_or (τ.toFun (meridianPath h (mem_of_diff_eq_core h hrange hcore)))
      with h1 | h1
    · exact absurd (exists_comap_inclusion_eq_of_isTubeMap h hS hST hrange hcore τ _
        (fun s => coe_meridianPath h _ s) h1) hno
    · exact h1

/-- **The product of two transports with values in `{1, -1}` which do not extend over the core
of a tube extends over the core.**  Let `ν` be a tube map in a space `X`, `T` a set containing
the tube and `S` an open set inside `T` such that `T \ S` is the core of the tube. -/
theorem exists_comap_inclusion_eq_mul (h : IsTubeMap ν) {S T : Set X} (hS : IsOpen S)
    (hST : S ⊆ T) (hrange : range ν ⊆ T) (hcore : T \ S = range fun s : ℝ => ν (s, 0))
    (τ τ' : PathTransport ↥S ℤˣ)
    (hτ : ¬∃ ρ : PathTransport ↥T ℤˣ, ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ)
    (hτ' : ¬∃ ρ : PathTransport ↥T ℤˣ,
      ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ') :
    ∃ ρ : PathTransport ↥T ℤˣ,
      ρ.comap ⟨inclusion hST, continuous_inclusion hST⟩ = τ.mul τ' := by
  refine exists_comap_inclusion_eq_of_isTubeMap h hS hST hrange hcore (τ.mul τ')
    (meridianPath h (mem_of_diff_eq_core h hrange hcore)) (fun s => coe_meridianPath h _ s) ?_
  rw [mul_toFun, (toFun_meridianPath_eq_neg_one_iff h hS hST hrange hcore τ).2 hτ,
    (toFun_meridianPath_eq_neg_one_iff h hS hST hrange hcore τ').2 hτ']
  rfl

end Units

end PathTransport
