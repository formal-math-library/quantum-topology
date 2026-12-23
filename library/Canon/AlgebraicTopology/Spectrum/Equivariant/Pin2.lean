import Canon.AlgebraicTopology.Spectrum.Equivariant.MahowaldInvariant
import Canon.RepresentationTheory.Pin2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Homotopy.Basic

open CategoryTheory Metric

noncomputable section

universe v u

/-- The setoid on `X ⊕ *` identifying the points of `A ⊕ *` with each other.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def Topology.collapseSetoid {X : Type*} (A : Set X) : Setoid (X ⊕ Unit) where
  r a b := a = b ∨ (Sum.elim (· ∈ A) (fun _ => True) a ∧ Sum.elim (· ∈ A) (fun _ => True) b)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, by
    rintro a b c (rfl | ⟨ha, hb⟩) (rfl | ⟨hb', hc⟩)
    exacts [Or.inl rfl, Or.inr ⟨hb', hc⟩, Or.inr ⟨ha, hb⟩, Or.inr ⟨ha, hc⟩]⟩

/-- The collapse `X/A = (X ⊔ *)/(A ⊔ *)`, identifying `A ⊔ *` to a point; `X/∅ = X₊`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
abbrev Topology.Collapse (X : Type*) [TopologicalSpace X] (A : Set X) : Type _ :=
  Quotient (Topology.collapseSetoid A)

/-- The base point of `X/A`, the class of `A ⊔ *`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def Topology.Collapse.base {X : Type*} [TopologicalSpace X] {A : Set X} : Topology.Collapse X A :=
  Quotient.mk (Topology.collapseSetoid A) (Sum.inr ())

/-- The representation sphere `S^V = B(V, r)/∂B(V, r)`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
abbrev Metric.ballSphere (V : Type*) [NormedAddCommGroup V] (r : ℝ) : Type _ :=
  Topology.Collapse (closedBall (0 : V) r) {x | ‖(x : V)‖ = r}

/-- The radial retraction `v ↦ (ε / max ε ‖v‖) • v` of `V` onto `B(V, ε)`, `ε > 0`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def Metric.radialRetraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ε : ℝ}
    (hε : 0 < ε) (v : V) : closedBall (0 : V) ε :=
  ⟨(ε / max ε ‖v‖) • v, by
    have hm : 0 < max ε ‖v‖ := lt_max_of_lt_left hε
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (div_nonneg hε.le hm.le),
      div_mul_eq_mul_div, div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le⟩

namespace Quaternion

/-- A finite-dimensional real normed Pin(2)-representation by isometries, continuous orbits.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
structure Pin2Rep where
  /-- The underlying space `V`. -/
  carrier : Type
  [normedAddCommGroup : NormedAddCommGroup carrier]
  [normedSpace : NormedSpace ℝ carrier]
  [finiteDimensional : FiniteDimensional ℝ carrier]
  /-- The action. -/
  ρ : Representation ℝ pin2 carrier
  norm_ρ : ∀ g v, ‖ρ g v‖ = ‖v‖
  continuous_ρ : ∀ v, Continuous fun g => ρ g v

attribute [instance] Pin2Rep.normedAddCommGroup Pin2Rep.normedSpace Pin2Rep.finiteDimensional

/-- The `RO(Pin(2))`-graded stems of a parameter category `C`, not the printed group: one graded
monoid. Only for `C` the genuine Pin(2)-stable homotopy category is it `π★^{Pin(2)}(S⁰)`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
abbrev Pin2Stem (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] : Type _ :=
  GradedMonoid (EquivariantStem (R := FDRep.realRepresentationRing pin2) C)

namespace Pin2Rep

/-- The class `[V] ∈ RO(Pin(2))`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def cls (V : Pin2Rep) : FDRep.realRepresentationRing pin2 :=
  FDRep.realRepresentationRing.ofRep V.ρ V.continuous_ρ

/-- The action of `g ∈ Pin(2)` on `S^V = B(V, r)/∂B(V, r)`, fixing the base point.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def sphereSMul (V : Pin2Rep) (r : ℝ) (g : pin2) : ballSphere V.carrier r → ballSphere V.carrier r :=
  Quotient.map (Sum.map (fun x : closedBall (0 : V.carrier) r => ⟨V.ρ g x, mem_closedBall_zero_iff.2
    ((V.norm_ρ g x).trans_le (mem_closedBall_zero_iff.1 x.2))⟩) id) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    refine Or.inr ⟨?_, ?_⟩
    · rcases a with x | u
      exacts [show ‖V.ρ g x‖ = r from (V.norm_ρ g x).trans ha, trivial]
    · rcases b with x | u
      exacts [show ‖V.ρ g x‖ = r from (V.norm_ρ g x).trans hb, trivial]

/-- A map `S^V → S^W` is Pin(2)-equivariant and pointed.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def IsEquivariantPointed {V W : Pin2Rep} {r s : ℝ}
    (f : C(ballSphere V.carrier r, ballSphere W.carrier s)) : Prop :=
  f Topology.Collapse.base = Topology.Collapse.base ∧
    ∀ g x, f (V.sphereSMul r g x) = W.sphereSMul s g (f x)

/-- The restriction of an isometric Pin(2)-action on `H` to an invariant finite-dimensional `V`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def ofInvariant {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (act : pin2 →* (H ≃ₗᵢ[ℝ] H)) (hact : ∀ v, Continuous fun g => act g v) (V : Submodule ℝ H)
    [FiniteDimensional ℝ V] (hV : ∀ g, ∀ v ∈ V, act g v ∈ V) : Pin2Rep where
  carrier := V
  ρ := { toFun := fun g => (act g).toLinearEquiv.toLinearMap.restrict (hV g)
         map_one' := LinearMap.ext fun v => Subtype.ext (by
           simp only [map_one, LinearMap.coe_restrict_apply, LinearEquiv.coe_coe,
             LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_one, id_eq,
             Module.End.one_apply])
         map_mul' := fun g h => LinearMap.ext fun v => Subtype.ext (by
           simp only [map_mul, LinearMap.coe_restrict_apply, LinearEquiv.coe_coe,
             LinearIsometryEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_mul,
             Function.comp_apply, Module.End.mul_apply]) }
  norm_ρ g v := (act g).norm_map v
  continuous_ρ v := continuous_induced_rng.2 (hact v)

/-- The direct sum `V ⊕ U`, on `V × U` with the sup norm, so that `B(V × U, r)` is
`B(V, r) × B(U, r)` and `B(V × U, r)/∂B(V × U, r)` is `S^V ∧ S^U`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def prod (V U : Pin2Rep) : Pin2Rep where
  carrier := V.carrier × U.carrier
  ρ := V.ρ.prod U.ρ
  norm_ρ g v := show max ‖V.ρ g v.1‖ ‖U.ρ g v.2‖ = max ‖v.1‖ ‖v.2‖ by rw [V.norm_ρ, U.norm_ρ]
  continuous_ρ v := (V.continuous_ρ v.1).prodMk (U.continuous_ρ v.2)

/-- For fixed `u ∈ B(U, s)`, the map `S^W → S^{W ⊕ U}`, `[w] ↦ [(w, u)]`, base point to base point.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def smashPoint (W U : Pin2Rep) {s : ℝ} (u : closedBall (0 : U.carrier) s) :
    ballSphere W.carrier s → ballSphere (W.prod U).carrier s :=
  Quotient.lift (Sum.elim (fun w => Quotient.mk _ (Sum.inl ⟨((w : W.carrier), (u : U.carrier)),
    mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
      ⟨mem_closedBall_zero_iff.1 w.2, mem_closedBall_zero_iff.1 u.2⟩)⟩)) fun _ =>
        Topology.Collapse.base) (by
    have key : ∀ w : closedBall (0 : W.carrier) s, ‖(w : W.carrier)‖ = s →
        (Quotient.mk _ (Sum.inl ⟨((w : W.carrier), (u : U.carrier)),
          mem_closedBall_zero_iff.2 (norm_prod_le_iff.2 ⟨mem_closedBall_zero_iff.1 w.2,
            mem_closedBall_zero_iff.1 u.2⟩)⟩) : ballSphere (W.prod U).carrier s) =
          Topology.Collapse.base := fun w hw => Quotient.sound (Or.inr ⟨show
        max ‖(w : W.carrier)‖ ‖(u : U.carrier)‖ = s by
          rw [hw, max_eq_left (mem_closedBall_zero_iff.1 u.2)], trivial⟩)
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    rcases p with x | _ <;> rcases q with y | _
    exacts [(key x hp).trans (key y hq).symm, key x hp, (key y hq).symm, rfl])

/-- `F : S^{V ⊕ U} → S^{W ⊕ U}` is `f ∧ id_{S^U}` for `f : S^V → S^W`: `[(v, u)] ↦ [(w, (s/r) u)]`
when `f [v] = [w]`, and to the base point when `f [v]` is the base point (`s / r` identifies
`B(U, r)` with `B(U, s)`). Continuity of `F` is a separate datum.
At `V ⊕ U = 0`, `F` of the base point is left free.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def IsSmashId {V W : Pin2Rep} (U : Pin2Rep) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (f : C(ballSphere V.carrier r, ballSphere W.carrier s))
    (F : C(ballSphere (V.prod U).carrier r, ballSphere (W.prod U).carrier s)) : Prop :=
  ∀ x : closedBall (0 : V.carrier × U.carrier) r,
    have hx := norm_prod_le_iff.1 (mem_closedBall_zero_iff.1 x.2)
    F (Quotient.mk _ (Sum.inl x)) = smashPoint W U ⟨(s / r) • (x : V.carrier × U.carrier).2,
      mem_closedBall_zero_iff.2 (by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hs.le hr.le), div_mul_eq_mul_div,
          div_le_iff₀ hr]
        exact mul_le_mul_of_nonneg_left hx.2 hs.le)⟩
      (f (Quotient.mk _ (Sum.inl ⟨(x : V.carrier × U.carrier).1,
        mem_closedBall_zero_iff.2 hx.1⟩)))

end Pin2Rep

/-- `Σ^∞` on Pin(2)-maps `f : S^V → S^W` (positive radii), into `π_{V-W}(S⁰)` of a stable
category `C` graded by `RO(Pin(2))`: invariant under equivariant pointed homotopy, `Σ^∞ id = 1`,
`Σ^∞ (g ∘ f) = Σ^∞ f · Σ^∞ g`, and stable: `Σ^∞ (f ∧ id_{S^U}) = Σ^∞ f` in `π★`.
This is an interface, not `Σ^∞`: a degenerate term (into the one-object category, every stem a
point) satisfies it, and it does not determine `Σ^∞` (one `C` carries terms with different
values). Not claimed: that a term is the genuine `Σ^∞` into the Pin(2)-stable category.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
structure Pin2SuspensionSpectrum (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] where
  /-- `Σ^∞ f`. -/
  sigmaInfty : ∀ {V W : Pin2Rep} {r s : ℝ}, C(ballSphere V.carrier r, ballSphere W.carrier s) →
    EquivariantStem C (V.cls - W.cls)
  sigmaInfty_homotopic : ∀ {V W : Pin2Rep} {r s : ℝ} {f f' : C(ballSphere V.carrier r,
    ballSphere W.carrier s)} (F : f.Homotopy f'), 0 < r → 0 < s →
    (∀ t, Pin2Rep.IsEquivariantPointed (F.curry t)) → sigmaInfty f = sigmaInfty f'
  sigmaInfty_id : ∀ {V : Pin2Rep} {r : ℝ}, 0 < r →
    (GradedMonoid.mk _ (sigmaInfty (ContinuousMap.id (ballSphere V.carrier r))) : Pin2Stem C) = 1
  sigmaInfty_comp : ∀ {U V W : Pin2Rep} {r s t : ℝ} (f : C(ballSphere U.carrier r,
    ballSphere V.carrier s)) (g : C(ballSphere V.carrier s, ballSphere W.carrier t)),
    0 < r → 0 < s → 0 < t → Pin2Rep.IsEquivariantPointed f → Pin2Rep.IsEquivariantPointed g →
    (GradedMonoid.mk _ (sigmaInfty (g.comp f)) : Pin2Stem C) =
      GradedMonoid.mk _ (sigmaInfty f) * GradedMonoid.mk _ (sigmaInfty g)
  sigmaInfty_smash : ∀ {V W : Pin2Rep} (U : Pin2Rep) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (f : C(ballSphere V.carrier r, ballSphere W.carrier s))
    (F : C(ballSphere (V.prod U).carrier r, ballSphere (W.prod U).carrier s)),
    Pin2Rep.IsEquivariantPointed f → Pin2Rep.IsSmashId U hr hs f F →
    (GradedMonoid.mk _ (sigmaInfty F) : Pin2Stem C) = GradedMonoid.mk _ (sigmaInfty f)

/-- A Seiberg–Witten map `SW = L + C : H₁ → H₂`: (I) `L` Fredholm, `C` continuous with relatively
compact images of bounded sets; (II) `0 < ε`, `‖SW 0‖ ≤ ε`, `‖SW x‖ ≤ ε → ‖x‖ ≤ R₀`; (III) Pin(2)
acts by linear isometries, `SW` and `L` are equivariant. The actions are strongly continuous.
This is a carrier of properties (I)–(III), not the map of `M`.
Not printed, added here: `L` is equivariant (the page prints only that `SW` is; it uses the
equivariance of `L` implicitly, as `V₁ = L⁻¹(V₂)` must be invariant); the actions are linear,
isometric and strongly continuous (the page says only that Pin(2) acts); `0 < ε` (the page uses
`ε > 0` only later); ⸤compact⸥ in (I) is read as relatively compact (compact closure);
Also chosen here: the scalars are real, and `H₁`, `H₂` are taken in `Type`.
Proved: `exists_equivariant_fredholm_compact_split` (averaging `L` over Pin(2) gives an
equivariant Fredholm `L'` and a compact `C'` with `SW = L' + C'`) and
`SeibergWittenMap.exists_of_map_equivariant`, so that the equivariance of `L` loses no printed
map.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered, pdf pp. 5–6 ((I)–(III) on p. 6).
Catalogue: ht-con-seiberg-witten-map-2. -/
structure SeibergWittenMap (H₁ H₂ : Type) [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [CompleteSpace H₁] [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂] where
  /-- The action of Pin(2) on `H₁` by linear isometries. -/
  act₁ : pin2 →* (H₁ ≃ₗᵢ[ℝ] H₁)
  /-- The action of Pin(2) on `H₂` by linear isometries. -/
  act₂ : pin2 →* (H₂ ≃ₗᵢ[ℝ] H₂)
  continuous_act₁ : ∀ v, Continuous fun g => act₁ g v
  continuous_act₂ : ∀ v, Continuous fun g => act₂ g v
  /-- The Fredholm part `L`. -/
  linearPart : H₁ →L[ℝ] H₂
  isFredholm : linearPart.IsFredholm
  /-- The compact part `C`. -/
  compactPart : H₁ → H₂
  continuous_compactPart : Continuous compactPart
  isCompact_closure_image : ∀ s, Bornology.IsBounded s → IsCompact (closure (compactPart '' s))
  /-- The radius `R₀` of property (II): `‖SW x‖ ≤ ε → ‖x‖ ≤ R₀`. -/
  R₀ : ℝ
  /-- The radius `ε > 0` of property (II). -/
  ε : ℝ
  ε_pos : 0 < ε
  norm_map_zero_le : ‖linearPart 0 + compactPart 0‖ ≤ ε
  norm_le_of_norm_map_le : ∀ x, ‖linearPart x + compactPart x‖ ≤ ε → ‖x‖ ≤ R₀
  linearPart_equivariant : ∀ g x, linearPart (act₁ g x) = act₂ g (linearPart x)
  map_equivariant : ∀ g x,
    linearPart (act₁ g x) + compactPart (act₁ g x) = act₂ g (linearPart x + compactPart x)

namespace SeibergWittenMap

variable {H₁ H₂ : Type} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
  (sw : SeibergWittenMap H₁ H₂) (V₂ : Submodule ℝ H₂) [FiniteDimensional ℝ V₂]

/-- `V₁ = L⁻¹(V₂)`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def domain : Submodule ℝ H₁ := V₂.comap (sw.linearPart : H₁ →ₗ[ℝ] H₂)

/-- `V₁ = L⁻¹(V₂)` is finite-dimensional, as `L` has finite-dimensional kernel.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
instance : FiniteDimensional ℝ (sw.domain V₂) := by
  have := sw.isFredholm.finite_ker
  refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker _
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (Submodule.map_comap_le _ V₂)))
    (Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (inf_le_right (a := sw.domain V₂)
      (b := LinearMap.ker (sw.linearPart : H₁ →ₗ[ℝ] H₂))))))

/-- The approximated Seiberg–Witten map on the domain over `V₂`: the linear part plus the
orthogonal projection onto `V₂` of the compact part `C`, as a continuous map into `V₂`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def approx : C(sw.domain V₂, V₂) :=
  haveI : CompleteSpace V₂ := FiniteDimensional.complete ℝ V₂
  ⟨fun x => ⟨sw.linearPart x, x.2⟩ + V₂.orthogonalProjectionOnto (sw.compactPart x),
    (Continuous.subtype_mk (sw.linearPart.continuous.comp continuous_subtype_val) _).add
      (V₂.orthogonalProjectionOnto.continuous.comp
        (sw.continuous_compactPart.comp continuous_subtype_val))⟩

/-- The choices: `V₂` finite-dimensional, Pin(2)-invariant, transverse to the image of `L`, and
large enough: `SW^apr(∂B(V₁, R₀ + 1)) ⊆ V₂ ∖ B(V₂, ε)`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
structure Approximation where
  /-- The chosen finite-dimensional subspace `V₂ ⊆ H₂`. -/
  V₂ : Submodule ℝ H₂
  [finiteDimensional : FiniteDimensional ℝ V₂]
  invariant : ∀ g, ∀ v ∈ V₂, sw.act₂ g v ∈ V₂
  sup_range_eq_top : V₂ ⊔ LinearMap.range (sw.linearPart : H₁ →ₗ[ℝ] H₂) = ⊤
  lt_norm_approx : ∀ x : sw.domain V₂, ‖(x : H₁)‖ = sw.R₀ + 1 → sw.ε < ‖sw.approx V₂ x‖

attribute [instance] Approximation.finiteDimensional

variable {sw}

/-- The induced map `(SW^apr)^∨ : S^{V₁} → S^{V₂}`, `[x] ↦ [retraction (SW^apr x)]`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-approximated-seiberg-witten-map-and-induced-map-of-represent. -/
def Approximation.sphereMap (a : sw.Approximation) :
    C(ballSphere (sw.domain a.V₂) (sw.R₀ + 1), ballSphere a.V₂ sw.ε) where
  toFun := Quotient.lift (Sum.elim (fun x => Quotient.mk _ (Sum.inl
    (radialRetraction sw.ε_pos (sw.approx a.V₂ x)))) fun _ => Topology.Collapse.base) (by
    have key : ∀ x : closedBall (0 : sw.domain a.V₂) (sw.R₀ + 1), ‖(x : sw.domain a.V₂)‖ =
        sw.R₀ + 1 → (Quotient.mk _ (Sum.inl (radialRetraction sw.ε_pos (sw.approx a.V₂ x))) :
          ballSphere a.V₂ sw.ε) = Topology.Collapse.base := fun x hc => by
      refine Quotient.sound (Or.inr ⟨?_, trivial⟩)
      have h := a.lt_norm_approx x hc
      have h0 := sw.ε_pos.trans h
      change ‖(sw.ε / max sw.ε ‖sw.approx a.V₂ x‖) • sw.approx a.V₂ x‖ = sw.ε
      rw [max_eq_right h.le, norm_smul, Real.norm_of_nonneg (div_nonneg sw.ε_pos.le h0.le),
        div_mul_cancel₀ _ h0.ne']
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    rcases p with x | u <;> rcases q with y | w
    exacts [(key x hp).trans (key y hq).symm, key x hp, (key y hq).symm, rfl])
  continuous_toFun := by
    have hA : Continuous fun x : closedBall (0 : sw.domain a.V₂) (sw.R₀ + 1) =>
        sw.approx a.V₂ x := (sw.approx a.V₂).continuous.comp continuous_subtype_val
    have hR : Continuous (radialRetraction (V := a.V₂) sw.ε_pos) := Continuous.subtype_mk
      ((continuous_const.div (continuous_const.max continuous_norm) fun _ =>
        (lt_max_of_lt_left sw.ε_pos).ne').smul continuous_id) _
    exact Continuous.quotient_lift (Continuous.sumElim
      (continuous_quotient_mk'.comp (continuous_inl.comp (hR.comp hA))) continuous_const) _

/-- The Pin(2)-representation `V₁` (invariant since `L` is equivariant).
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def Approximation.domainRep (a : sw.Approximation) : Pin2Rep :=
  Pin2Rep.ofInvariant sw.act₁ sw.continuous_act₁ (sw.domain a.V₂) fun g v hv =>
    show sw.linearPart (sw.act₁ g v) ∈ a.V₂ from
      sw.linearPart_equivariant g v ▸ a.invariant g _ hv

/-- The Pin(2)-representation `V₂`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def Approximation.targetRep (a : sw.Approximation) : Pin2Rep :=
  Pin2Rep.ofInvariant sw.act₂ sw.continuous_act₂ a.V₂ a.invariant

/-- `Σ^∞((SW^apr)^∨)` in the stems of `C`, in degree `V₁ - V₂`: the value is relative to the
interface `S` and the chosen approximation `a`, not `BF(M)`.
See more: hopkins-lin-shi-xu-10-8, §1.2, unnumbered.
Catalogue: ht-con-bauer-furuta-invariant. -/
def bauerFuruta {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] (S : Pin2SuspensionSpectrum C)
    (a : sw.Approximation) : EquivariantStem C (a.domainRep.cls - a.targetRep.cls) :=
  S.sigmaInfty (V := a.domainRep) (W := a.targetRep) a.sphereMap

end SeibergWittenMap

/-- `[H] = B + 2(1 + D) ∈ RO(Pin(2))`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def pin2ClassH : FDRep.realRepresentationRing pin2 := pin2GenB + 2 * (1 + pin2GenD)

/-- Auxiliary: `γ ∘ a_H^p = a_R̃^q` (`a_H^p` first), `p ≥ 1`, relative to given `a_H ∈ π_{-H}`,
`a_R̃ ∈ π_{-R̃}`, forcing `γ ∈ π_{pH-qR̃}`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15 (auxiliary; the printed notion is
`IsFurutaMahowaldClassOf`).
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def IsFurutaMahowaldClass {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] (aH : EquivariantStem C (-pin2ClassH))
    (aR : EquivariantStem C (-pin2GenD)) (p q : ℕ) (γ : Pin2Stem C) : Prop :=
  1 ≤ p ∧ (GradedMonoid.mk _ aH : Pin2Stem C) ^ p * γ = (GradedMonoid.mk _ aR : Pin2Stem C) ^ q

namespace Pin2Rep

/-- The zero representation, on `PUnit`: `S^0 = B(0, 1)/∂B(0, 1)` is two points, `0` and `∞`.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14 (2), p. 7; §1.4, example (3), p. 9.
Catalogue: ht-def-equivariant-euler-class. -/
def zero : Pin2Rep where
  carrier := PUnit
  ρ := 1
  norm_ρ _ _ := rfl
  continuous_ρ _ := continuous_of_const fun _ _ => Subsingleton.elim _ _

/-- `H`: Pin(2) acting on `ℍ` by left multiplication (`pin2Quaternion`), by isometries.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14 (1), p. 6.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def quaternion : Pin2Rep where
  carrier := ℍ[ℝ]
  ρ := pin2Quaternion
  norm_ρ g v := by
    show ‖((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v‖ = ‖v‖
    rw [norm_mul, CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2, one_mul]
  continuous_ρ v :=
    ((continuous_subtype_val.comp continuous_subtype_val).mul continuous_const :
      Continuous fun g : pin2 => ((g : unitary ℍ[ℝ]) : ℍ[ℝ]) * v)

/-- `R̃`: Pin(2) acting on `ℝ` by the sign `±1` (`pin2Sign`), by isometries.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14 (1), p. 6.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def sign : Pin2Rep where
  carrier := ℝ
  ρ := pin2Sign
  norm_ρ g v := by
    have hn : (g : ℍ[ℝ]).re ^ 2 + (g : ℍ[ℝ]).imI ^ 2 + (g : ℍ[ℝ]).imJ ^ 2 +
        (g : ℍ[ℝ]).imK ^ 2 = 1 := by
      have h1 := CStarRing.norm_of_mem_unitary (g : unitary ℍ[ℝ]).2
      have h2 := Quaternion.normSq_eq_norm_mul_self ((g : unitary ℍ[ℝ]) : ℍ[ℝ])
      rw [h1, mul_one, Quaternion.normSq_def'] at h2
      linear_combination h2
    show ‖((g : ℍ[ℝ]).re ^ 2 + (g : ℍ[ℝ]).imI ^ 2 - (g : ℍ[ℝ]).imJ ^ 2 -
      (g : ℍ[ℝ]).imK ^ 2) * v‖ = ‖v‖
    rw [norm_mul]
    rcases mem_pin2.1 g.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h3, h4] at hn ⊢
      rw [show (g : ℍ[ℝ]).re ^ 2 + (g : ℍ[ℝ]).imI ^ 2 - 0 ^ 2 - 0 ^ 2 = 1 by linear_combination hn,
        norm_one, one_mul]
    · rw [h3, h4] at hn ⊢
      rw [show 0 ^ 2 + 0 ^ 2 - (g : ℍ[ℝ]).imJ ^ 2 - (g : ℍ[ℝ]).imK ^ 2 = -1 by
        linear_combination -hn, norm_neg, norm_one, one_mul]
  continuous_ρ v := by
    have hc : Continuous fun q : pin2 => ((q : unitary ℍ[ℝ]) : ℍ[ℝ]) :=
      continuous_subtype_val.comp continuous_subtype_val
    have h1 := continuous_re.comp hc
    have h2 := continuous_imI.comp hc
    have h3 := continuous_imJ.comp hc
    have h4 := continuous_imK.comp hc
    simp only [pin2Sign, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.smul_apply,
      Module.End.one_apply, smul_eq_mul]
    fun_prop

/-- The inclusion `S^0 ↪ S^V` of the points `0` and `∞`, which every `V` fixes (radii `1`):
`[0] ↦ [0]`, base point to base point.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14 (2), p. 7; §1.4, example (3), p. 9.
Catalogue: ht-def-equivariant-euler-class. -/
def fixedPointInclusion (V : Pin2Rep) : C(ballSphere zero.carrier 1, ballSphere V.carrier 1) where
  toFun := Quotient.lift (Sum.elim (fun _ => Quotient.mk _ (Sum.inl
    ⟨0, mem_closedBall_self zero_le_one⟩)) fun _ => Topology.Collapse.base) (by
    have : Subsingleton zero.carrier := inferInstanceAs (Subsingleton PUnit)
    have key : ∀ x : closedBall (0 : zero.carrier) 1, ‖(x : zero.carrier)‖ ≠ 1 := fun x h => by
      rw [Subsingleton.elim (x : zero.carrier) 0, norm_zero] at h
      exact zero_ne_one h
    rintro p q (rfl | ⟨hp, hq⟩)
    · rfl
    rcases p with x | _
    · exact absurd hp (key x)
    rcases q with y | _
    · exact absurd hq (key y)
    rfl)
  continuous_toFun :=
    Continuous.quotient_lift (Continuous.sumElim continuous_const continuous_const) _

end Pin2Rep

/-- `[0] = 0` is not proved here.
See more: hopkins-lin-shi-xu-10-8, Theorem 1.14 (2), p. 7; §1.4, example (3), p. 9.
Catalogue: ht-def-equivariant-euler-class. -/
def Pin2SuspensionSpectrum.eulerClass {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] (S : Pin2SuspensionSpectrum C)
    (V : Pin2Rep) : EquivariantStem C (Pin2Rep.zero.cls - V.cls) :=
  S.sigmaInfty (V := Pin2Rep.zero) (W := V) V.fixedPointInclusion

/-- `γ` is a Furuta–Mahowald class of level `(p, q)`, `p ≥ 1`, for `Σ^∞ = S`: `γ ∘ a_H^p = a_R̃^q`
(`a_H^p` first), where `a_H`, `a_R̃` are `S.eulerClass` of the inclusions `S^0 ↪ S^H` and
`S^0 ↪ S^R̃` of fixed points. Not claimed: that `S` is the genuine Pin(2)-stable `Σ^∞`.
See more: hopkins-lin-shi-xu-10-8, Definition 1.15.
Catalogue: ht-def-furuta-mahowald-class-of-level-p-q. -/
def IsFurutaMahowaldClassOf {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [HasShift C (FDRep.realRepresentationRing pin2)] (S : Pin2SuspensionSpectrum C) (p q : ℕ)
    (γ : Pin2Stem C) : Prop :=
  1 ≤ p ∧ (GradedMonoid.mk _ (S.eulerClass Pin2Rep.quaternion) : Pin2Stem C) ^ p * γ =
    (GradedMonoid.mk _ (S.eulerClass Pin2Rep.sign) : Pin2Stem C) ^ q

end Quaternion
