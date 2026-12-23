/-
The periods of a lift of a torus into the horoballs.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.CuspPeriods
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood

/-!
# The periods of a torus in the horoballs

A lift to hyperbolic space of a map of a torus into the region of the cusps lies in one horoball.
If two of its periods are the generators of the conjugate of the lattice of a cusp, the horoball
is the translate of the horoball of that cusp, as a translation of a horoball keeps no other one;
so the periods are a homomorphism of `ℤ × ℤ` onto the lattice, which is bijective.

## Main results

* `LowDimensionalTopology.Tower.exists_period_of_loop`: a loop of the torus goes to a period.
* `LowDimensionalTopology.Tower.exists_horoball_periods`: the horoball and the periods.
-/

open Set Filter Topology Pointwise Hyperbolic Hyperbolic.UpperHalfSpace Manifold3.Straighten
  Complex
open scoped MatrixGroups

noncomputable section

universe u

namespace LowDimensionalTopology.Tower

variable {X : Type u} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ}

/-- Elements of the group that agree at a point are equal. -/
theorem eq_of_apply_eq {γ γ' : S.Γ} {x : UpperHalfSpace} (h : γ.1 x = γ'.1 x) : γ = γ' :=
  eq_of_inv_mul_eq_one (Subtype.ext (S.free _ (γ⁻¹ * γ').2 x (by
    rw [Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply, ← h]
    exact γ.1.symm_apply_apply x)))

/-- **A loop of a torus goes to a period** of a lift. -/
theorem exists_period_of_loop {T : Set (EuclideanSpace ℝ (Fin 3))}
    {cc : ℂ → EuclideanSpace ℝ (Fin 3)} (hcc : Continuous cc) (hr : range cc = T)
    (hiff : ∀ v w, cc v = cc w ↔ ∃ a b : ℤ, v - w = a + b * I) (f : C(↥T, X))
    (Lt : C(ℂ, UpperHalfSpace)) (hLt : ∀ w, S.proj (Lt w) = f ⟨cc w, hr ▸ mem_range_self w⟩)
    (w₀ : ℂ) (ℓ : Path (⟨cc w₀, hr ▸ mem_range_self w₀⟩ : ↥T) ⟨cc w₀, hr ▸ mem_range_self w₀⟩)
    (g : S.Γ) (G : Path (Lt w₀) (g.1 (Lt w₀))) (hG : ∀ s, S.proj (G s) = f (ℓ s)) :
    ∃ p : ℤ × ℤ, Lt (w₀ + (p.1 + p.2 * I)) = g.1 (Lt w₀) := by
  let F : ℂ → T := fun w => ⟨cc w, hr ▸ mem_range_self w⟩
  obtain ⟨hF, -⟩ := exists_homeomorph_latticeTorus (e := gaussianEquiv) (F := F)
    (hcc.subtype_mk _) (fun y => by
      obtain ⟨w, hw⟩ := hr.symm.subset y.2
      exact ⟨w, Subtype.ext hw⟩)
    fun v w => Subtype.ext_iff.trans ((hiff v w).trans latticeTorus_gaussianEquiv.symm)
  let ℓ' := hF.liftPath ℓ.toContinuousMap w₀ ℓ.source
  have hℓ : ∀ s, F (ℓ' s) = ℓ s := fun s => congrFun (hF.liftPath_lifts _ _ _) s
  have hℓ0 : ℓ' 0 = w₀ := hF.liftPath_zero _ _ _
  have heq : ∀ s, Lt (ℓ' s) = G s := congrFun (S.proj_isCoveringMap.eq_of_comp_eq
    (Lt.continuous.comp ℓ'.continuous) G.continuous
    (funext fun s => (hLt _).trans ((congrArg f (hℓ s)).trans (hG s).symm)) 0
    ((congrArg Lt hℓ0).trans G.source.symm))
  obtain ⟨a, b, hab⟩ :=
    (hiff (ℓ' 1) w₀).1 (congrArg Subtype.val ((hℓ 1).trans ℓ.target))
  exact ⟨(a, b), by rw [← hab, add_sub_cancel, heq, G.target]⟩

/-- **The null vector of a coordinate is the only one** whose product with the vectors of three
equally spaced points at one height is constant, up to a factor. -/
theorem exists_cuspVector_eq_smul (g : SL(2, ℂ)) {u : Fin 4 → ℝ} (hu : lorentz u u = 0)
    (hcl : u ∈ closure futureCone) (hne : u ≠ 0) {b : ℂ} (hb : b ≠ 0) (p : UpperHalfSpace)
    (h1 : lorentz (toHyperboloid (g • shift b p)) u = lorentz (toHyperboloid (g • p)) u)
    (h2 : lorentz (toHyperboloid (g • shift b (shift b p))) u =
      lorentz (toHyperboloid (g • shift b p)) u) :
    ∃ r : ℝ, 0 < r ∧ cuspVector g = r • u := by
  set v := (lorentzRep (moebius g)).symm u
  have huv : u = lorentzRep (moebius g) v := (ContinuousLinearEquiv.apply_symm_apply _ _).symm
  have hval : ∀ x, lorentz (toHyperboloid (g • x)) u = lorentz (toHyperboloid x) v := fun x => by
    rw [huv, show g • x = moebius g x from rfl, ← lorentzRep_toHyperboloid, lorentz_lorentzRep]
  rw [hval, hval] at h1 h2
  rw [huv, lorentz_lorentzRep, lorentz_apply] at hu
  have ht : p.t ≠ 0 := p.t_pos.ne'
  have h30 : (v 3 - v 0) * Complex.normSq b = 0 := by
    simp only [lorentz_apply, toHyperboloid, UpperHalfSpace.shift, UpperHalfSpace.mk_z,
      UpperHalfSpace.mk_t, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.normSq_apply, Complex.add_re, Complex.add_im] at h1 h2 ⊢
    field_simp at h1 h2
    linear_combination (1 / 2) * h2 - (1 / 2) * h1
  have h3 : v 3 = v 0 := sub_eq_zero.1
    ((mul_eq_zero.1 h30).resolve_right (mt Complex.normSq_eq_zero.1 hb))
  rw [h3] at hu
  have h12 := (mul_self_add_mul_self_eq_zero (a := v 1) (b := v 2)).1 (by linarith)
  have hv : u = v 0 • cuspVector g := by
    rw [huv, cuspVector, ← map_smul]
    congr 1
    funext j
    fin_cases j <;> simp [h3, h12.1, h12.2]
  have h0 : 0 < v 0 := by
    have h := time_pos_of_mem_closure hcl hne
    rw [hv, Pi.smul_apply, smul_eq_mul] at h
    exact pos_of_mul_pos_left h
      (time_pos_of_mem_closure (cuspVector_mem g).2.1 (cuspVector_mem g).2.2.2).le
  exact ⟨(v 0)⁻¹, inv_pos.2 h0, by rw [hv, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]⟩

/-- The products with a translate of the null vector are minus the reciprocals of the heights. -/
theorem lorentz_lorentzRep_cuspVector (g : SL(2, ℂ)) (ε : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (x : UpperHalfSpace) :
    lorentz (toHyperboloid (ε x)) (lorentzRep ε (cuspVector g)) = -(1 / (g⁻¹ • x).t) := by
  rw [← lorentzRep_toHyperboloid, lorentz_lorentzRep]
  conv_lhs => rw [← smul_inv_smul g x]
  rw [cuspVector, show g • g⁻¹ • x = moebius g (g⁻¹ • x) from rfl, ← lorentzRep_toHyperboloid,
    lorentz_lorentzRep, lorentz_toHyperboloid_infinity]

/-- An element taking a point of a translate of a horoball into it is a translation of it. -/
theorem exists_conj_of_mem_image (C : CuspSystem S k) {i : Fin k} {δ ζ : S.Γ} {x : UpperHalfSpace}
    (hx : x ∈ δ.1 '' highPart (C.g i) 1) (hζ : ζ.1 x ∈ δ.1 '' highPart (C.g i) 1) :
    ∃ n : ℤ × ℤ, δ * (C.m i ^ n.1 * C.l i ^ n.2) * δ⁻¹ = ζ := by
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨y', hy', he⟩ := hζ
  obtain ⟨a, b, hab⟩ := (mem_closure_pair_iff_exists_zpow_mul_zpow (C.apply_m i) (C.apply_l i)).1
    (C.eq_of_meet i i (δ⁻¹ * ζ * δ).1 (δ⁻¹ * ζ * δ).2 ⟨y', ⟨y, hy, by
      rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, IsometryEquiv.mul_apply,
        IsometryEquiv.mul_apply, ← he]
      exact δ.1.symm_apply_apply y'⟩, hy'⟩).2
  exact ⟨(a, b), by rw [show C.m i ^ a * C.l i ^ b = δ⁻¹ * ζ * δ from Subtype.ext hab]; group⟩

/-- **A translation keeps one horoball only.**  If the conjugate of a translation of a cusp keeps
a point of a translate of a horoball in it, that is the translate of the horoball of the cusp. -/
theorem image_highPart_eq_of_conj_mem (C : CuspSystem S k) {i c : Fin k} {δ γ : S.Γ}
    {x : UpperHalfSpace} (hx : x ∈ γ.1 '' highPart (C.g c) 1)
    (hmx : (δ * C.m i * δ⁻¹).1 x ∈ γ.1 '' highPart (C.g c) 1) :
    γ.1 '' highPart (C.g c) 1 = δ.1 '' highPart (C.g i) 1 := by
  obtain ⟨⟨a, b⟩, hab⟩ := exists_conj_of_mem_image C hx hmx
  dsimp only at hab
  set ε := γ⁻¹ * δ with hε
  set τ : ℂ := a * C.a c + b * C.b c
  set o := UpperHalfSpace.mk 0 1 one_pos
  have hετ : C.m c ^ a * C.l c ^ b = ε * C.m i * ε⁻¹ := by
    rw [show ε * C.m i * ε⁻¹ = γ⁻¹ * (δ * C.m i * δ⁻¹) * γ by rw [hε]; group, ← hab]
    group
  have hzero : ∀ y : UpperHalfSpace, shift 0 y = y := fun y =>
    (translation_apply_eq_self_iff _ y).2 rfl
  have hτ : τ ≠ 0 := fun h0 => by
    have h := zpow_mul_zpow_apply_smul (C.apply_m c) (C.apply_l c) a b o
    rw [show (a : ℂ) * C.a c + b * C.b c = τ from rfl, h0, hzero] at h
    have h1 : ε * C.m i * ε⁻¹ = 1 := eq_of_apply_eq (x := C.g c • o) (by
      rw [← hετ, Subgroup.coe_mul, Subgroup.coe_zpow, Subgroup.coe_zpow, Subgroup.coe_one]
      exact h)
    rw [conj_eq_one_iff] at h1
    have h2 := C.apply_m i o
    rw [h1, Subgroup.coe_one] at h2
    refine (C.linearIndependent i).ne_zero 0 ((translation_apply_eq_self_iff _ o).1 ?_)
    exact (smul_left_cancel (C.g i) h2).symm
  have hshift : ∀ x, lorentz (toHyperboloid (C.g c • shift τ x))
      (lorentzRep ε.1 (cuspVector (C.g i))) =
      lorentz (toHyperboloid (C.g c • x)) (lorentzRep ε.1 (cuspVector (C.g i))) := fun x => by
    set y := (ε.1).symm (C.g c • x)
    have hy : C.g c • x = ε.1 y := (ε.1.apply_symm_apply _).symm
    have hz : C.g c • shift τ x = ε.1 ((C.m i).1 y) := by
      rw [← zpow_mul_zpow_apply_smul (C.apply_m c) (C.apply_l c) a b x]
      exact congrArg (fun z : S.Γ => z.1 (C.g c • x)) hετ
    have ht : ((C.g i)⁻¹ • (C.m i).1 y).t = ((C.g i)⁻¹ • y).t := by
      conv_lhs => rw [← smul_inv_smul (C.g i) y, C.apply_m, inv_smul_smul]
      rfl
    rw [hz, hy, lorentz_lorentzRep_cuspVector, lorentz_lorentzRep_cuspVector, ht]
  obtain ⟨hnull, hclos, -, hne⟩ := cuspVector_mem (C.g i)
  obtain ⟨r, hr, hru⟩ := exists_cuspVector_eq_smul (C.g c)
    (u := lorentzRep ε.1 (cuspVector (C.g i)))
    (by rw [lorentz_lorentzRep, hnull])
    (map_mem_closure (lorentzRep ε.1).continuous hclos fun v hv => lorentzRep_mem_futureCone _ hv)
    (fun h0 => hne ((lorentzRep ε.1).map_eq_zero_iff.1 h0)) hτ o (hshift _) (hshift _)
  obtain ⟨rfl, hεcl⟩ := eq_of_cuspVector_eq
    (show S.IsCuspCoordinates C.m C.l C.g C.a C.b from
      ⟨C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩) hr hru
  have hset : ε.1 '' highPart (C.g i) 1 = highPart (C.g i) 1 :=
    image_smul_setOf_t_mem_of_mem_closure (C.apply_m i) (C.apply_l i) hεcl (Ioi 1)
  conv_rhs => rw [show δ = γ * ε by rw [hε]; group, Subgroup.coe_mul, IsometryEquiv.coe_mul,
    image_comp, hset]

/-- **An element keeping the label of a cusp** is one of its translations. -/
theorem exists_conj_of_smul_labels (C : CuspSystem S k) {i : Fin k} {δ η : S.Γ}
    {o : UpperHalfSpace}
    (hη : η • labels (distanceForm S.Γ o) (lorentzRep δ.1 (cuspVector (C.g i))) =
      labels (distanceForm S.Γ o) (lorentzRep δ.1 (cuspVector (C.g i)))) :
    ∃ n : ℤ × ℤ, δ * (C.m i ^ n.1 * C.l i ^ n.2) * δ⁻¹ = η := by
  set A := labels (distanceForm S.Γ o) (cuspVector (C.g i))
  set h := δ⁻¹ * η * δ with hh
  have hA : h • A = A := by
    rw [show labels (distanceForm S.Γ o) (lorentzRep δ.1 (cuspVector (C.g i))) = δ • A from
      (isLabelSpace_lorentz S o).labels_map δ _] at hη
    rw [mul_smul, mul_smul, hη, inv_smul_smul]
  obtain ⟨⟨d, hd⟩, -, -⟩ := exists_mem_labels_cuspVector C i o
  have hm : ∀ d : S.Γ, C.g i • shift (C.a i) ((C.g i)⁻¹ • d.1 o) = (C.m i * d).1 o := fun d => by
    rw [← C.apply_m, smul_inv_smul]
    rfl
  have hmA : ∀ d ∈ A, C.m i * d ∈ A := fun d hd e => by
    refine le_of_eq_of_le ?_ (hd e)
    rw [distanceForm_cuspVector, distanceForm_cuspVector, ← hm, inv_smul_smul]
    rfl
  have hval : ∀ d : S.Γ, lorentz (toHyperboloid (d.1 o)) (lorentzRep (h⁻¹).1 (cuspVector (C.g i))) =
      -(1 / ((C.g i)⁻¹ • (h * d).1 o).t) := fun d => by
    rw [← lorentz_lorentzRep_cuspVector (C.g i) (h⁻¹).1 ((h * d).1 o), ← IsometryEquiv.mul_apply,
      ← Subgroup.coe_mul, inv_mul_cancel_left]
  have hpair : ∀ d ∈ A, lorentz (toHyperboloid (C.g i • shift (C.a i) ((C.g i)⁻¹ • d.1 o)))
      (lorentzRep (h⁻¹).1 (cuspVector (C.g i))) =
      lorentz (toHyperboloid (d.1 o)) (lorentzRep (h⁻¹).1 (cuspVector (C.g i))) := fun d hd => by
    have hmem : ∀ d' ∈ A, h * d' ∈ A := fun d' hd' =>
      hA.subset (smul_mem_smul_set (a := h) hd')
    have := apply_eq_of_mem_labels (hmem _ (hmA d hd)) (hmem d hd)
    rw [distanceForm_cuspVector, distanceForm_cuspVector] at this
    rw [hm, hval, hval, this]
  obtain ⟨hnull, hclos, -, hne⟩ := cuspVector_mem (C.g i)
  obtain ⟨s, hs, hsu⟩ := exists_cuspVector_eq_smul (C.g i)
    (u := lorentzRep (h⁻¹).1 (cuspVector (C.g i)))
    (by rw [lorentz_lorentzRep, hnull])
    (map_mem_closure (lorentzRep (h⁻¹).1).continuous hclos
      fun v hv => lorentzRep_mem_futureCone _ hv)
    (fun h0 => hne ((lorentzRep (h⁻¹).1).map_eq_zero_iff.1 h0))
    (show C.a i ≠ 0 from (C.linearIndependent i).ne_zero 0) ((C.g i)⁻¹ • d.1 o)
    (by simpa only [smul_inv_smul] using hpair d hd)
    (by
      have h2 := hpair _ (hmA d hd)
      rwa [← hm d, inv_smul_smul] at h2)
  have hcl := Subgroup.inv_mem _ (eq_of_cuspVector_eq
    (show S.IsCuspCoordinates C.m C.l C.g C.a C.b from
      ⟨C.linearIndependent, C.apply_m, C.apply_l, C.eq_of_meet, C.cover⟩) hs hsu).2
  rw [Subgroup.coe_inv, inv_inv] at hcl
  obtain ⟨a, b, hab⟩ :=
    (mem_closure_pair_iff_exists_zpow_mul_zpow (C.apply_m i) (C.apply_l i)).1 hcl
  exact ⟨(a, b), by rw [show C.m i ^ a * C.l i ^ b = h from Subtype.ext hab, hh]; group⟩

/-- **The periods in the horoballs.**  A lift of a doubly periodic map into the cusps with the
generators of the conjugate of a cusp among its periods is in the translate of the horoball of
that cusp, and its periods are the elements keeping the cusp, each once. -/
theorem exists_horoball_periods (C : CuspSystem S k) (i : Fin k) (δ : S.Γ)
    (Lt : C(ℂ, UpperHalfSpace))
    (hper : ∀ w (p : ℤ × ℤ), S.proj (Lt (w + (p.1 + p.2 * I))) = S.proj (Lt w))
    (hmem : ∀ w, S.proj (Lt w) ∈ cuspRegion S C.g 1) (w₀ : ℂ)
    (hm : ∃ p : ℤ × ℤ, Lt (w₀ + (p.1 + p.2 * I)) = (δ * C.m i * δ⁻¹).1 (Lt w₀))
    (hl : ∃ p : ℤ × ℤ, Lt (w₀ + (p.1 + p.2 * I)) = (δ * C.l i * δ⁻¹).1 (Lt w₀)) :
    (∀ w, Lt w ∈ δ.1 '' highPart (C.g i) 1) ∧
    ∃ π : ℤ × ℤ → S.Γ, (∀ w (p : ℤ × ℤ), Lt (w + (p.1 + p.2 * I)) = (π p).1 (Lt w)) ∧
      ∀ (o : UpperHalfSpace) (γ : S.Γ), γ • labels (distanceForm S.Γ o)
          (lorentzRep δ.1 (cuspVector (C.g i))) =
          labels (distanceForm S.Γ o) (lorentzRep δ.1 (cuspVector (C.g i))) →
        ∃! p, π p = γ := by
  -- one horoball holds the lift
  obtain ⟨u, hu⟩ : ∃ u : Fin k × S.Γ, range Lt ⊆ u.2.1 '' highPart (C.g u.1) 1 :=
    (isPreconnected_range Lt.continuous).exists_subset_of_subset_iUnion (range_nonempty _)
      (fun u => u.2.1.toHomeomorph.isOpenMap _ (isOpen_highPart (C.g u.1) 1))
      (C.eq_or_disjoint le_rfl) (by
        rw [← C.preimage_cuspRegion 1]
        rintro _ ⟨w, rfl⟩
        exact hmem w)
  obtain ⟨pm, hpm⟩ := hm
  rw [image_highPart_eq_of_conj_mem C (hu ⟨w₀, rfl⟩) (hu ⟨_, hpm⟩)] at hu
  have hδ : ∀ w, Lt w ∈ δ.1 '' highPart (C.g i) 1 := fun w => hu ⟨w, rfl⟩
  -- the periods
  have hπ : ∀ p : ℤ × ℤ, ∃ π : S.Γ, ∀ w, Lt (w + (p.1 + p.2 * I)) = π.1 (Lt w) := fun p => by
    obtain ⟨π, hπ, he⟩ := S.proj_eq_iff_exists_mem.1 (hper 0 p).symm
    exact ⟨⟨π, hπ⟩, congrFun (S.proj_isCoveringMap.eq_of_comp_eq
      (Lt.continuous.comp (continuous_add_const _)) (π.continuous.comp Lt.continuous)
      (funext fun w => (hper w p).trans
        (S.proj_eq_iff_exists_mem.2 ⟨π, hπ, rfl⟩)) 0 he.symm)⟩
  choose π hπ using hπ
  refine ⟨hδ, π, fun w p => hπ p w, fun o η hη => ?_⟩
  -- the periods are a bijection onto the lattice
  choose N hN using fun p => exists_conj_of_mem_image C (hδ w₀) (hπ p w₀ ▸ hδ _)
  let φ : ℤ × ℤ → S.Γ := fun n => δ * (C.m i ^ n.1 * C.l i ^ n.2) * δ⁻¹
  have hinj : Function.Injective φ := fun n n' he => by
    have h := congrArg Subtype.val (mul_left_cancel (mul_right_cancel he))
    exact Prod.ext_iff.2
      ((zpow_mul_zpow_eq_iff (C.apply_m i) (C.apply_l i) (C.linearIndependent i)).1 h)
  have hφadd : ∀ n n', φ (n + n') = φ n * φ n' := fun n n' => by
    have h : C.m i ^ (n + n').1 * C.l i ^ (n + n').2 =
        C.m i ^ n.1 * C.l i ^ n.2 * (C.m i ^ n'.1 * C.l i ^ n'.2) := Subtype.ext
      (zpow_mul_zpow_mul (C.apply_m i) (C.apply_l i) n.1 n.2 n'.1 n'.2).symm
    simp only [φ, h]
    group
  have hNadd : ∀ p p', N (p + p') = N p + N p' := fun p p' => hinj <| by
    rw [hφadd]
    simp only [φ, hN]
    refine eq_of_apply_eq (x := Lt 0) ?_
    rw [Subgroup.coe_mul, IsometryEquiv.mul_apply, ← hπ, ← hπ p', ← hπ p]
    congr 1
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    ring
  obtain ⟨pl, hpl⟩ := hl
  have hNm : N pm = (1, 0) := hinj <| by
    simp only [φ, hN]
    exact eq_of_apply_eq (x := Lt w₀) ((hπ _ w₀).symm.trans (by simpa using hpm))
  have hNl : N pl = (0, 1) := hinj <| by
    simp only [φ, hN]
    exact eq_of_apply_eq (x := Lt w₀) ((hπ _ w₀).symm.trans (by simpa using hpl))
  let f := (AddMonoidHom.mk' N hNadd).toIntLinearMap
  have hsurj : Function.Surjective f := fun n => by
    refine ⟨n.1 • pm + n.2 • pl, ?_⟩
    rw [map_add, map_smul, map_smul]
    show n.1 • N pm + n.2 • N pl = n
    rw [hNm, hNl]
    simp
  obtain ⟨n, rfl⟩ := exists_conj_of_smul_labels C hη
  obtain ⟨p, hp⟩ := hsurj n
  have hp' : N p = n := hp
  have hπp : π p = φ n := hp' ▸ (hN p).symm
  refine ⟨p, hπp, fun q hq => OrzechProperty.injective_of_surjective_endomorphism f hsurj
    (hinj (((hN q).trans (hq.trans hπp.symm)).trans (hN p).symm))⟩

end LowDimensionalTopology.Tower
