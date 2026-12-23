import Canon.NumberTheory.Automorphic.CuspidalCohomology

/-!
# The right regular action on the smooth automorphic functions of a given level

For an open subgroup `K` of the finite points, the smooth functions on `Γ \ G(𝔸) / K` are stable
under the right derivatives `(X φ)(g) = d/dt φ(g exp tX)|₀` and under right translation by a
subgroup `K_∞` of the real points. If `exp (t Ad(k) X) = k exp(tX) k⁻¹`, these make up a
`(𝔤, K_∞)`-action.

## Main results

* `ComplementaryLemmas.rightRegular`: the right regular `(𝔤, K_∞)`-action.
* `ComplementaryLemmas.isRightRegular_rightRegular`: it is the right regular one.
-/

open AutomorphicForm AutomorphicRepresentation
open scoped Manifold ContDiff

noncomputable section

namespace ComplementaryLemmas

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
  {Γ : Subgroup (Ginf × Gfin)} {K : Subgroup Gfin}

/-- The smooth function `x ↦ φ(x, y)` on the real points. -/
def realSlice (φ : smoothAutomorphicFunctions 𝓜 Γ K) (y : Gfin) : smoothComplexFunctions 𝓜 Ginf :=
  ⟨fun x => φ.1 (x, y), φ.2.1 y⟩

/-- The right derivative `(X φ)(x, y) = d/dt φ(x exp tX, y)|₀`. -/
def rightDeriv (X : GroupLieAlgebra 𝓜 Ginf) (φ : smoothAutomorphicFunctions 𝓜 Γ K)
    (g : Ginf × Gfin) : ℂ :=
  (D.deriv X (realSlice φ g.2)).1 g.1

/-- The right derivative is the derivative along `t ↦ g exp tX`. -/
theorem hasDerivAt_rightDeriv (X : GroupLieAlgebra 𝓜 Ginf)
    (φ : smoothAutomorphicFunctions 𝓜 Γ K) (g : Ginf × Gfin) :
    HasDerivAt (fun t : ℝ => φ.1 (g.1 * D.exp (t • X), g.2)) (rightDeriv D X φ g) 0 :=
  D.hasDerivAt X (realSlice φ g.2) g.1

/-- A function which is right invariant under an open subgroup is locally constant. -/
theorem isLocallyConstant_of_mul_right {G S : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {U : Subgroup G} (hU : IsOpen (U : Set G)) {f : G → S}
    (hf : ∀ u ∈ U, ∀ g, f (g * u) = f g) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 fun g => ?_
  have h : (fun x => g⁻¹ * x) ⁻¹' (U : Set G) ∈ nhds g :=
    (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds
      (by rw [inv_mul_cancel]; exact hU.mem_nhds U.one_mem)
  filter_upwards [h] with x hx
  rw [← hf _ hx g, mul_inv_cancel_left]

variable [IsTopologicalGroup Gfin]

/-- The right derivative of a smooth automorphic function is one of the same level. -/
theorem rightDeriv_mem (hK : IsOpen (K : Set Gfin)) (X : GroupLieAlgebra 𝓜 Ginf)
    (φ : smoothAutomorphicFunctions 𝓜 Γ K) :
    rightDeriv D X φ ∈ smoothAutomorphicFunctions 𝓜 Γ K := by
  have hk : ∀ k ∈ K, ∀ g, rightDeriv D X φ (g * (1, k)) = rightDeriv D X φ g := fun k hk g => by
    refine (hasDerivAt_rightDeriv D X φ (g * (1, k))).unique ?_
    refine (hasDerivAt_rightDeriv D X φ g).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t => ?_)
    refine Eq.trans ?_ (φ.2.2.2.2 k hk (g.1 * D.exp (t • X), g.2))
    exact congrArg φ.1 (Prod.ext (by simp) rfl)
  refine ⟨fun y => (D.deriv X (realSlice φ y)).2, fun x => ?_, fun γ hγ g => ?_, hk⟩
  · refine isLocallyConstant_of_mul_right hK fun k hkK y => ?_
    have h : (x, y * k) = (x, y) * ((1 : Ginf), k) := Prod.ext (mul_one x).symm rfl
    exact (congrArg _ h).trans (hk k hkK (x, y))
  · refine (hasDerivAt_rightDeriv D X φ (γ * g)).unique ?_
    refine (hasDerivAt_rightDeriv D X φ g).congr_of_eventuallyEq (Filter.Eventually.of_forall
      fun t => ?_)
    refine Eq.trans ?_ (φ.2.2.2.1 γ hγ (g.1 * D.exp (t • X), g.2))
    exact congrArg φ.1 (Prod.ext (mul_assoc _ _ _) rfl)

/-- The right derivative of `X ∈ 𝔤` as an operator on the smooth automorphic functions. -/
def rightDerivOp (hK : IsOpen (K : Set Gfin)) (X : GroupLieAlgebra 𝓜 Ginf) :
    Module.End ℂ (smoothAutomorphicFunctions 𝓜 Γ K) where
  toFun φ := ⟨rightDeriv D X φ, rightDeriv_mem D hK X φ⟩
  map_add' φ ψ := Subtype.ext <| funext fun g => congrFun (congrArg Subtype.val
    ((D.deriv X).map_add (realSlice φ g.2) (realSlice ψ g.2))) g.1
  map_smul' c φ := Subtype.ext <| funext fun g => congrFun (congrArg Subtype.val
    ((D.deriv X).map_smul c (realSlice φ g.2))) g.1

omit [CompleteSpace E] [IsTopologicalGroup Gfin] in
/-- The right translate by a real point of a smooth automorphic function is one. -/
theorem rightTranslate_mem (k : Ginf) (φ : smoothAutomorphicFunctions 𝓜 Γ K) :
    (fun g => φ.1 (g * (k, 1))) ∈ smoothAutomorphicFunctions 𝓜 Γ K := by
  refine ⟨fun y => ?_, fun x => ?_, fun γ hγ g => ?_, fun u hu g => ?_⟩
  · have h : (fun x => φ.1 ((x, y) * (k, 1))) = (fun x => φ.1 (x, y)) ∘ (· * k) :=
      funext fun x => congrArg φ.1 (Prod.ext rfl (mul_one y))
    exact h ▸ (φ.2.1 y).comp contMDiff_mul_right
  · have h : (fun y => φ.1 ((x, y) * (k, 1))) = fun y => φ.1 (x * k, y) :=
      funext fun y => congrArg φ.1 (Prod.ext rfl (mul_one y))
    exact h ▸ φ.2.2.1 (x * k)
  · exact (congrArg φ.1 (mul_assoc _ _ _)).trans (φ.2.2.2.1 γ hγ (g * (k, 1)))
  · refine Eq.trans (congrArg φ.1 (Prod.ext ?_ ?_)) (φ.2.2.2.2 u hu (g * (k, 1))) <;> simp

/-- Right translation by a subgroup of the real points, as a representation. -/
def rightTranslateRep (Kinf : Subgroup Ginf) :
    Representation ℂ Kinf (smoothAutomorphicFunctions 𝓜 Γ K) where
  toFun k :=
    { toFun := fun φ => ⟨fun g => φ.1 (g * ((k : Ginf), 1)), rightTranslate_mem (k : Ginf) φ⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun φ => Subtype.ext <| funext fun g => congrArg φ.1 (mul_one g)
  map_mul' k l := LinearMap.ext fun φ => Subtype.ext <| funext fun g =>
    congrArg φ.1 (Prod.ext (mul_assoc _ _ _).symm (by simp))

attribute [local instance] LieRing.ofAssociativeRing

variable {Kinf : Subgroup Ginf} {Ad : Kinf →* Module.End ℝ (GroupLieAlgebra 𝓜 Ginf)}

/-- The right regular `(𝔤, K_∞)`-action on the smooth automorphic functions of an open level, for
an action `Ad` of `K_∞` on `𝔤` with `exp (t Ad(k) X) = k exp(tX) k⁻¹`. -/
def rightRegular (hK : IsOpen (K : Set Gfin)) (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf)
    (t : ℝ), D.exp (t • Ad k X) = k * D.exp (t • X) * (k : Ginf)⁻¹) :
    GKAction (GroupLieAlgebra 𝓜 Ginf) Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K) where
  lie :=
    { toFun := rightDerivOp D hK
      map_add' := fun X Y => LinearMap.ext fun φ => Subtype.ext <| funext fun g => congrFun
        (congrArg Subtype.val (LinearMap.congr_fun (D.deriv.map_add X Y) (realSlice φ g.2))) g.1
      map_smul' := fun c X => LinearMap.ext fun φ => Subtype.ext <| funext fun g => congrFun
        (congrArg Subtype.val (LinearMap.congr_fun (D.deriv.map_smul c X) (realSlice φ g.2))) g.1 }
  map_lie X Y := LinearMap.ext fun φ => Subtype.ext <| funext fun g => congrFun
    (congrArg Subtype.val (LinearMap.congr_fun (D.deriv.map_lie X Y) (realSlice φ g.2))) g.1
  rep := rightTranslateRep Kinf
  conj_eq k X := LinearMap.ext fun φ => Subtype.ext <| funext fun g => by
    refine HasDerivAt.unique (hasDerivAt_rightDeriv D X (rightTranslateRep Kinf k⁻¹ φ)
      (g * ((k : Ginf), 1))) ?_
    refine (hasDerivAt_rightDeriv D (Ad k X) φ g).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    refine congrArg φ.1 (Prod.ext ?_ ?_)
    · simp [hAd, mul_assoc]
    · simp

/-- The action is the right regular one. -/
theorem isRightRegular_rightRegular (hK : IsOpen (K : Set Gfin))
    (hAd : ∀ (k : Kinf) (X : GroupLieAlgebra 𝓜 Ginf) (t : ℝ),
      D.exp (t • Ad k X) = k * D.exp (t • X) * (k : Ginf)⁻¹) :
    (rightRegular D hK hAd (Γ := Γ)).IsRightRegular D where
  lie_apply X φ := funext fun g => (hasDerivAt_rightDeriv D X φ g).deriv.symm
  rep_apply _ _ := rfl

end ComplementaryLemmas
