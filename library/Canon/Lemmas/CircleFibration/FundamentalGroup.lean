import Canon.Lemmas.CircleFibration.Defs
import Canon.Lemmas.Covering.QuotientPullback
import Canon.Topology.FibersOverCircle

/-!
# The fundamental group of a fibre of a fibration over the circle

Let `f : N → S¹` be the mapping torus of a homeomorphism of its fibre `F = f⁻¹(f x₀)`, in the
form of `Topology.CircleBundle.IsUnwrapping`: the fibre product of `f` with `Circle.exp` is the
product of the line and `F`.  Then the inclusion in `N` of the component `C₀` of `x₀` in `F` is
injective on fundamental groups, and its image is the kernel of the class `φ : π₁(N, x₀) → ℤ`
induced by `f`.

The fibre product is a covering of `N` (`isCoveringMap_unwrappedProj`).  A loop class of `N` at
`x₀` lifts to a loop at the point `(x₀, arg (f x₀))` exactly when its image under `f` has winding
number zero (`mem_range_map_unwrappedProj_iff`).  The slice of the product over `arg (f x₀)` is
the fibre `F`, and the product retracts to it by deformation.
-/

open unitInterval

namespace Topology.CircleBundle

variable {N : Type*} [TopologicalSpace N] (f : C(N, Circle))

/-- The projection of the unwrapped space of `f : N → S¹` to `N`. -/
abbrev unwrappedProj : C(Unwrapped f, N) := ⟨fun q => q.1.1, by fun_prop⟩

/-- The point `(x₀, arg (f x₀))` of the unwrapped space of `f`, over `x₀`. -/
noncomputable abbrev unwrappedBase (x₀ : N) : Unwrapped f :=
  ⟨(x₀, Complex.arg (f x₀ : ℂ)), (Circle.exp_arg _).symm⟩

/-- The projection of the unwrapped space of a map to the circle is a covering map. -/
theorem isCoveringMap_unwrappedProj : IsCoveringMap (unwrappedProj f) := by
  let _ := Circle.isAddQuotientCoveringMap_exp.pullbackAddAction f
  exact (Circle.isAddQuotientCoveringMap_exp.pullback f.continuous).isCoveringMap

/-- The lift to the unwrapped space of a loop class `γ` of `N` at `x₀`, started at
`(x₀, arg (f x₀))`, ends at the point whose second coordinate is the end point of the lift through
`Circle.exp` of the image of `γ` under `f`, started at `arg (f x₀)`. -/
theorem snd_monodromy_unwrappedProj (x₀ : N) (γ : FundamentalGroup N x₀) :
    ((isCoveringMap_unwrappedProj f).monodromy γ ⟨unwrappedBase f x₀, rfl⟩).1.1.2 =
      (Circle.isCoveringMap_exp.monodromy (FundamentalGroup.map f x₀ γ)
        (Circle.argLift (f x₀)) : ℝ) := by
  induction γ using Path.Homotopic.Quotient.ind with | mk c =>
  have hc : c 0 = unwrappedProj f (unwrappedBase f x₀) := c.source
  set Γ := (isCoveringMap_unwrappedProj f).liftPath c (unwrappedBase f x₀) hc with hΓdef
  have hΓ : ∀ t, (Γ t).1.1 = c t := fun t =>
    congrFun ((isCoveringMap_unwrappedProj f).liftPath_lifts c (unwrappedBase f x₀) hc) t
  have hΓ0 : Γ 0 = unwrappedBase f x₀ :=
    (isCoveringMap_unwrappedProj f).liftPath_zero c (unwrappedBase f x₀) hc
  have key := Circle.monodromy_exp_mk_eq (c.map f.continuous)
    ⟨fun t => (Γ t).1.2, by fun_prop⟩ (fun t => by
      show Circle.exp (Γ t).1.2 = f (c t)
      rw [← (Γ t).2, hΓ t])
  have h0 : (Γ 0).1.2 = Complex.arg (f x₀ : ℂ) := by rw [hΓ0]
  show (Γ 1).1.2 = _
  refine Eq.trans ?_ key.symm
  show (Γ 1).1.2 = (Γ 1).1.2 + (Complex.arg (f x₀ : ℂ) - (Γ 0).1.2)
  rw [h0, sub_self, add_zero]

/-- The winding number of a loop class of the circle vanishes exactly when its lift through
`Circle.exp` started at `arg z` ends at `arg z`. -/
theorem windingNumber_eq_one_iff {z : Circle} (γ : FundamentalGroup Circle z) :
    Circle.windingNumber z γ = 1 ↔
      (Circle.isCoveringMap_exp.monodromy γ (Circle.argLift z) : ℝ) = Complex.arg (z : ℂ) := by
  obtain ⟨n, hn⟩ := Circle.exists_monodromy_exp_eq γ (Circle.argLift z)
  have harg : (Circle.argLift z : ℝ) = Complex.arg (z : ℂ) := rfl
  have hwn : Circle.windingNumber z γ = Multiplicative.ofAdd n := by
    show Multiplicative.ofAdd (round (((Circle.isCoveringMap_exp.monodromy γ (Circle.argLift z) : ℝ)
      - (Circle.argLift z : ℝ)) / (2 * Real.pi))) = _
    rw [hn, add_sub_cancel_left, Circle.round_int_mul_two_pi_div]
  rw [hwn, hn, harg]
  constructor
  · intro h
    have h0 : n = 0 := h
    rw [h0]
    simp
  · intro h
    have h1 : (n : ℝ) * (2 * Real.pi) = 0 := by linarith
    have h2 : (n : ℝ) = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · exact absurd h (by positivity)
    have h0 : n = 0 := by exact_mod_cast h2
    rw [h0]
    rfl

/-- A loop class of `N` at `x₀` is the image of a loop class of the unwrapped space at
`(x₀, arg (f x₀))` exactly when its image under `f` has winding number zero. -/
theorem mem_range_map_unwrappedProj_iff (x₀ : N) (γ : FundamentalGroup N x₀) :
    γ ∈ (FundamentalGroup.map (unwrappedProj f) (unwrappedBase f x₀)).range ↔
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = 1 := by
  rw [windingNumber_eq_one_iff, ← snd_monodromy_unwrappedProj]
  constructor
  · rintro ⟨δ, rfl⟩
    have h := (isCoveringMap_unwrappedProj f).monodromy_map (x := unwrappedBase f x₀)
      (y := unwrappedBase f x₀) δ
    exact congrArg (fun e : (unwrappedProj f) ⁻¹' {x₀} => e.1.1.2) h
  · intro h
    induction γ using Path.Homotopic.Quotient.ind with | mk c =>
    have hc : c 0 = unwrappedProj f (unwrappedBase f x₀) := c.source
    set Γ := (isCoveringMap_unwrappedProj f).liftPath c (unwrappedBase f x₀) hc with hΓdef
    have hΓ : ∀ t, (Γ t).1.1 = c t := fun t =>
      congrFun ((isCoveringMap_unwrappedProj f).liftPath_lifts c (unwrappedBase f x₀) hc) t
    have hΓ0 : Γ 0 = unwrappedBase f x₀ :=
      (isCoveringMap_unwrappedProj f).liftPath_zero c (unwrappedBase f x₀) hc
    have h1 : (Γ 1).1.2 = Complex.arg (f x₀ : ℂ) := h
    have hΓ1 : Γ 1 = unwrappedBase f x₀ :=
      Subtype.ext (Prod.ext ((hΓ 1).trans c.target) h1)
    refine ⟨Path.Homotopic.Quotient.mk ⟨Γ, hΓ0, hΓ1⟩, ?_⟩
    show Path.Homotopic.Quotient.mk
      ((⟨Γ, hΓ0, hΓ1⟩ : Path (unwrappedBase f x₀) (unwrappedBase f x₀)).map
        (unwrappedProj f).continuous) = Path.Homotopic.Quotient.mk c
    exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hΓ))

section Unwrapping

variable {f} {x₀ : N} {Φ : Unwrapped f ≃ₜ ℝ × ↥(f ⁻¹' {f x₀})}
  {h : ↥(f ⁻¹' {f x₀}) ≃ₜ ↥(f ⁻¹' {f x₀})}

/-- The point of the unwrapped space that corresponds to a point of the fibre at the level
`arg (f x₀)` has second coordinate `arg (f x₀)`. -/
theorem IsUnwrapping.snd_symm_arg (hΦ : IsUnwrapping f x₀ Φ h) (y : ↥(f ⁻¹' {f x₀})) :
    (Φ.symm (Complex.arg (f x₀ : ℂ), y)).1.2 = Complex.arg (f x₀ : ℂ) := by
  rw [← hΦ.fst_apply, Φ.apply_symm_apply]

/-- The base point of the fibre at the level `arg (f x₀)` corresponds to the base point of the
unwrapped space. -/
theorem IsUnwrapping.symm_arg_base (hΦ : IsUnwrapping f x₀ Φ h) :
    Φ.symm (Complex.arg (f x₀ : ℂ), ⟨x₀, rfl⟩) = unwrappedBase f x₀ :=
  Subtype.ext (Prod.ext (hΦ.symm_arg _) (hΦ.snd_symm_arg _))

/-- The base point of the unwrapped space corresponds to the base point of the fibre at the
level `arg (f x₀)`. -/
theorem IsUnwrapping.apply_base (hΦ : IsUnwrapping f x₀ Φ h) :
    Φ (unwrappedBase f x₀) = (Complex.arg (f x₀ : ℂ), ⟨x₀, rfl⟩) := by
  rw [← hΦ.symm_arg_base, Φ.apply_symm_apply]

/-- A continuous map from a preconnected space to `N` with values in a set `F`, one of them
`x₀`, has its values in the connected component of `x₀` in `F`. -/
theorem mem_connectedComponentIn_of_continuous {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {F : Set N} {x₀ : N} {g : A → N} (hg : Continuous g)
    (hF : ∀ a, g a ∈ F) (a₀ : A) (h₀ : g a₀ = x₀) (a : A) :
    g a ∈ connectedComponentIn F x₀ :=
  (isPreconnected_range hg).subset_connectedComponentIn ⟨a₀, h₀⟩ (Set.range_subset_iff.2 hF)
    ⟨a, rfl⟩

/-- Two loops at `x₀` in the component of `x₀` in its fibre that are homotopic in `N` are
homotopic in the component: the homotopy lifts to the unwrapped space, a product of the line and
the fibre, and is projected to the fibre. -/
theorem IsUnwrapping.homotopic_of_map_homotopic (hΦ : IsUnwrapping f x₀ Φ h)
    {α β : Path (⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩ :
      ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀)) ⟨x₀, mem_connectedComponentIn rfl⟩}
    (hαβ : (α.map continuous_subtype_val).Homotopic (β.map continuous_subtype_val)) :
    α.Homotopic β := by
  obtain ⟨G⟩ := hαβ
  let j : C(↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), Unwrapped f) :=
    ⟨fun y => Φ.symm (Complex.arg (f x₀ : ℂ), ⟨y.1, connectedComponentIn_subset _ _ y.2⟩),
      by fun_prop⟩
  have hpj : ∀ y, (j y).1.1 = y.1 := fun y => hΦ.symm_arg _
  have hΦj : ∀ y, ((Φ (j y)).2 : N) = y.1 := fun y => by
    show ((Φ (Φ.symm _)).2 : N) = y.1
    rw [Φ.apply_symm_apply]
  have hrel : (j.comp α.toContinuousMap).HomotopicRel (j.comp β.toContinuousMap) {0, 1} := by
    refine ((isCoveringMap_unwrappedProj f).homotopicRel_iff_comp
      (f₀ := j.comp α.toContinuousMap) (f₁ := j.comp β.toContinuousMap) (S := {0, 1})
      ⟨0, Or.inl rfl, ?_⟩).2 ?_
    · show j (α 0) = j (β 0)
      rw [α.source, β.source]
    · have e0 : (ContinuousMap.comp ⟨unwrappedProj f, (isCoveringMap_unwrappedProj f).continuous⟩
          (j.comp α.toContinuousMap)) = (α.map continuous_subtype_val).toContinuousMap := by
        ext t
        exact hpj (α t)
      have e1 : (ContinuousMap.comp ⟨unwrappedProj f, (isCoveringMap_unwrappedProj f).continuous⟩
          (j.comp β.toContinuousMap)) = (β.map continuous_subtype_val).toContinuousMap := by
        ext t
        exact hpj (β t)
      rw [e0, e1]
      exact ⟨G⟩
  obtain ⟨G'⟩ := hrel
  have h0 : ∀ s, G' (0, s) = j (α s) := fun s => G'.map_zero_left s
  have h1 : ∀ s, G' (1, s) = j (β s) := fun s => G'.map_one_left s
  have hrel' : ∀ t, ∀ s ∈ ({0, 1} : Set I), G' (t, s) = j (α s) := fun t s hs => G'.prop t s hs
  have hcont : Continuous fun ts : I × I => ((Φ (G' ts)).2 : N) := by fun_prop
  have hK : ∀ ts : I × I,
      ((Φ (G' ts)).2 : N) ∈ connectedComponentIn (f ⁻¹' {f x₀}) x₀ := fun ts =>
    mem_connectedComponentIn_of_continuous hcont (fun a => (Φ (G' a)).2.2) (0, 0)
      (by rw [h0, hΦj, α.source]) ts
  exact ⟨{
    toFun := fun ts => ⟨((Φ (G' ts)).2 : N), hK ts⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun s => Subtype.ext (by
      show ((Φ (G' (0, s))).2 : N) = (α s).1
      rw [h0, hΦj])
    map_one_left := fun s => Subtype.ext (by
      show ((Φ (G' (1, s))).2 : N) = (β s).1
      rw [h1, hΦj])
    prop' := fun t s hs => Subtype.ext (by
      show ((Φ (G' (t, s))).2 : N) = (α s).1
      rw [hrel' t s hs, hΦj]) }⟩

/-- The image under `f` of a loop in the component of `x₀` in its fibre has winding number
zero: the loop lifts to a loop in the unwrapped space, at the level `arg (f x₀)`. -/
theorem IsUnwrapping.windingNumber_map_eq_one (hΦ : IsUnwrapping f x₀ Φ h)
    (α : Path (⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩ :
      ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀)) ⟨x₀, mem_connectedComponentIn rfl⟩) :
    Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀
      (Path.Homotopic.Quotient.mk (α.map continuous_subtype_val))) = 1 := by
  rw [← mem_range_map_unwrappedProj_iff]
  have hsrc : Φ.symm (Complex.arg (f x₀ : ℂ),
      ⟨(α 0).1, connectedComponentIn_subset _ _ (α 0).2⟩) = unwrappedBase f x₀ := by
    rw [← hΦ.symm_arg_base]
    congr 3
    rw [α.source]
  have htgt : Φ.symm (Complex.arg (f x₀ : ℂ),
      ⟨(α 1).1, connectedComponentIn_subset _ _ (α 1).2⟩) = unwrappedBase f x₀ := by
    rw [← hΦ.symm_arg_base]
    congr 3
    rw [α.target]
  let δ : Path (unwrappedBase f x₀) (unwrappedBase f x₀) :=
    { toFun := fun t => Φ.symm (Complex.arg (f x₀ : ℂ),
        ⟨(α t).1, connectedComponentIn_subset _ _ (α t).2⟩)
      continuous_toFun := by fun_prop
      source' := hsrc
      target' := htgt }
  refine ⟨Path.Homotopic.Quotient.mk δ, ?_⟩
  show Path.Homotopic.Quotient.mk (δ.map (unwrappedProj f).continuous) = _
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => hΦ.symm_arg _))

/-- A loop of `N` at `x₀` whose image under `f` has winding number zero is homotopic to a loop
in the component of `x₀` in its fibre: it lifts to a loop in the unwrapped space, a product of the
line and the fibre, which is pushed along the line to the level `arg (f x₀)`. -/
theorem IsUnwrapping.exists_path_map_homotopic (hΦ : IsUnwrapping f x₀ Φ h) (c : Path x₀ x₀)
    (hc : Circle.windingNumber (f x₀)
      (FundamentalGroup.map f x₀ (Path.Homotopic.Quotient.mk c)) = 1) :
    ∃ α : Path (⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩ :
      ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀)) ⟨x₀, mem_connectedComponentIn rfl⟩,
      (α.map continuous_subtype_val).Homotopic c := by
  obtain ⟨δq, hδq⟩ := (mem_range_map_unwrappedProj_iff f x₀ _).2 hc
  induction δq using Path.Homotopic.Quotient.ind with | mk δ =>
  have hδc : (δ.map (unwrappedProj f).continuous).Homotopic c :=
    Path.Homotopic.Quotient.eq.1 hδq
  have hcont : Continuous fun t : I => ((Φ (δ t)).2 : N) := by fun_prop
  have hδ0 : ((Φ (δ 0)).2 : N) = x₀ := by rw [δ.source, hΦ.apply_base]
  have hδ1 : ((Φ (δ 1)).2 : N) = x₀ := by rw [δ.target, hΦ.apply_base]
  have hmem : ∀ t : I, ((Φ (δ t)).2 : N) ∈ connectedComponentIn (f ⁻¹' {f x₀}) x₀ := fun t =>
    mem_connectedComponentIn_of_continuous hcont (fun a => (Φ (δ a)).2.2) 0 hδ0 t
  let α : Path (⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩ :
      ↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀)) ⟨x₀, mem_connectedComponentIn rfl⟩ :=
    { toFun := fun t => ⟨((Φ (δ t)).2 : N), hmem t⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext hδ0
      target' := Subtype.ext hδ1 }
  refine ⟨α, Path.Homotopic.trans ⟨?_⟩ hδc⟩
  exact
    { toFun := fun ts => (Φ.symm ((ts.1 : ℝ) * (Φ (δ ts.2)).1 +
        (1 - (ts.1 : ℝ)) * Complex.arg (f x₀ : ℂ), (Φ (δ ts.2)).2)).1.1
      continuous_toFun := by fun_prop
      map_zero_left := fun s => by
        show (Φ.symm (((0 : I) : ℝ) * (Φ (δ s)).1 +
          (1 - ((0 : I) : ℝ)) * Complex.arg (f x₀ : ℂ), (Φ (δ s)).2)).1.1 = ((Φ (δ s)).2 : N)
        rw [Set.Icc.coe_zero, zero_mul, zero_add, sub_zero, one_mul]
        exact hΦ.symm_arg _
      map_one_left := fun s => by
        show (Φ.symm (((1 : I) : ℝ) * (Φ (δ s)).1 +
          (1 - ((1 : I) : ℝ)) * Complex.arg (f x₀ : ℂ), (Φ (δ s)).2)).1.1 = (δ s).1.1
        rw [Set.Icc.coe_one, one_mul, sub_self, zero_mul, add_zero, Prod.mk.eta,
          Φ.symm_apply_apply]
      prop' := fun t s hs => by
        have hs' : δ s = unwrappedBase f x₀ := by
          rcases hs with rfl | rfl
          · exact δ.source
          · exact δ.target
        show (Φ.symm ((t : ℝ) * (Φ (δ s)).1 +
          (1 - (t : ℝ)) * Complex.arg (f x₀ : ℂ), (Φ (δ s)).2)).1.1 = ((Φ (δ s)).2 : N)
        rw [hs', hΦ.apply_base]
        have e : (t : ℝ) * Complex.arg (f x₀ : ℂ) + (1 - (t : ℝ)) * Complex.arg (f x₀ : ℂ) =
            Complex.arg (f x₀ : ℂ) := by ring
        show (Φ.symm ((t : ℝ) * Complex.arg (f x₀ : ℂ) +
          (1 - (t : ℝ)) * Complex.arg (f x₀ : ℂ), _)).1.1 = x₀
        rw [e]
        exact hΦ.symm_arg _ }

end Unwrapping

/-- The inclusion of the component of the base point in its fibre is injective on fundamental
groups, and its image is the kernel of `φ`: the unwrapped space is a covering of `N`, a product of
the line and the fibre, and the loops that lift to loops are those on which `φ` vanishes. -/
theorem injective_map_component_and_range_eq_ker {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {Φ h} (hΦ : IsUnwrapping f x₀ Φ h)
    (hfφ : ∀ γ : FundamentalGroup N x₀,
      Circle.windingNumber (f x₀) (FundamentalGroup.map f x₀ γ) = φ γ) :
    Function.Injective (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), N))
        ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩) ∧
      (FundamentalGroup.map
        (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(connectedComponentIn (f ⁻¹' {f x₀}) x₀), N))
        ⟨x₀, mem_connectedComponentIn (rfl : x₀ ∈ f ⁻¹' {f x₀})⟩).range = φ.ker := by
  constructor
  · intro a b hab
    induction a using Path.Homotopic.Quotient.ind with | mk α =>
    induction b using Path.Homotopic.Quotient.ind with | mk β =>
    exact Path.Homotopic.Quotient.eq.2
      (hΦ.homotopic_of_map_homotopic (Path.Homotopic.Quotient.eq.1 hab))
  · ext γ
    rw [MonoidHom.mem_ker, ← hfφ]
    constructor
    · rintro ⟨a, rfl⟩
      induction a using Path.Homotopic.Quotient.ind with | mk α =>
      exact hΦ.windingNumber_map_eq_one α
    · intro hγ
      induction γ using Path.Homotopic.Quotient.ind with | mk c =>
      obtain ⟨α, hα⟩ := hΦ.exists_path_map_homotopic c hγ
      exact ⟨Path.Homotopic.Quotient.mk α, Path.Homotopic.Quotient.eq.2 hα⟩

end Topology.CircleBundle
