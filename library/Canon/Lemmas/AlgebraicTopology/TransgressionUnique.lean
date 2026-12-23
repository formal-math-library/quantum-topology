/-
Cochain-level lemmas for the transgression of a universal principal bundle.
-/
import Canon.Lemmas.AlgebraicTopology.IntegerLineBundle
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Cochains on a universal principal bundle

Let `p : E → B` be a universal principal `G`-bundle and `f : G → E` the inclusion of the fibre
through a point `e₀`.  The composite `p ∘ f` is constant and `E` is contractible; this file draws
the consequences for singular cochains that the transgression needs.

## Main results

* `TransgressionCochains.mem_coboundaries_of_contractibleSpace`: on a contractible space every
  cocycle of positive degree is a coboundary.
* `TransgressionCochains.pullCochain_orbit_mem_cocycles_iff`: if `δ β = p^* ω`, the restriction of
  `β` to the fibre is a cocycle exactly when `ω` vanishes on the singular simplex at the base
  point.
* `TransgressionCochains.exists_transgression_cochain`: every cocycle `ω` of degree `n + 1` on `B`
  is cohomologous to a cocycle `ω'` with `p^* ω' = δ β` for a cochain `β` on `E` whose restriction
  to the fibre is a cocycle.
* `TransgressionCochains.pullCochain_sub_mem_coboundaries`: if `δ β = p^* ω` and `δ β' = p^* ω'`
  with `ω`, `ω'` cohomologous of degree `n + 2`, and the restriction of `β` to the fibre is a
  cocycle, then the restrictions of `β` and `β'` to the fibre differ by a coboundary.
* `TransgressionCochains.exists_pullCochain_sub_eq_const`: in degree `0` the restrictions of `β`
  and `β'` to the fibre differ by a constant function.
* `TransgressionCochains.exists_transgression_cochain_at`: a pair `(ω, β)` as above for the fibre
  through `e₀` gives a pair for the fibre through any other point `e₁`, with cohomologous `ω`
  and cohomologous restrictions to the fibres.
-/

universe u v

open CategoryTheory Simplicial Opposite IntegerLineBundle

noncomputable section

namespace TransgressionCochains

/-- The pullback along a composite is the composite of the pullbacks. -/
theorem pullCochain_comp (F : Type v) {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ)
    (c : Z.SimplexCochain F n) :
    TopCat.pullCochain F (f ≫ g) n c = TopCat.pullCochain F f n (TopCat.pullCochain F g n c) := by
  funext σ
  change c ((TopCat.toSSet.map (f ≫ g)).app (op ⦋n⦌) σ) =
    c ((TopCat.toSSet.map g).app (op ⦋n⦌) ((TopCat.toSSet.map f).app (op ⦋n⦌) σ))
  rw [Functor.map_comp]
  rfl

/-- The pullback along the identity is the identity. -/
theorem pullCochain_id (F : Type v) {X : TopCat.{u}} (n : ℕ) (c : X.SimplexCochain F n) :
    TopCat.pullCochain F (𝟙 X) n c = c := by
  funext σ
  change c ((TopCat.toSSet.map (𝟙 X)).app (op ⦋n⦌) σ) = c σ
  rw [CategoryTheory.Functor.map_id]
  rfl

variable (F : Type v) [AddCommGroup F]

/-- The coboundary of a coboundary vanishes. -/
theorem coboundary_coboundary (X : TopCat.{u}) (n : ℕ) (c : X.SimplexCochain F n) :
    X.singularCoboundary F (n + 1) (X.singularCoboundary F n c) = 0 :=
  AlgebraicTopology.singularCoboundary_sq_apply ℤ X F n c

/-- On a contractible space every cocycle of positive degree is a coboundary. -/
theorem mem_coboundaries_of_contractibleSpace (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ)
    (c : X.SimplexCochain F (n + 1)) (hc : c ∈ X.singularCocycles F (n + 1)) :
    c ∈ X.singularCoboundaries F (n + 1) := by
  have hsub := AlgebraicTopology.subsingleton_singularCohomology_of_contractibleSpace ℤ X F
    (Nat.succ_ne_zero n)
  have hc' : c ∈ AlgebraicTopology.singularCocyclesB ℤ X F (n + 1) := hc
  have h0 : @Eq (AlgebraicTopology.singularCohomologyB ℤ X F (n + 1))
      (Submodule.Quotient.mk ⟨c, hc'⟩) 0 := Subsingleton.elim _ _
  obtain ⟨ψ, hψ⟩ := AlgebraicTopology.mem_singularCoboundaries_succ_iff.1
    (AlgebraicTopology.singularCohomologyB.mk_eq_zero_iff.1 h0)
  exact ⟨ψ, hψ⟩

/-- Singular coboundaries in the two descriptions of singular cochains. -/
theorem mem_coboundaries_iff (X : Type u) [TopologicalSpace X] (n : ℕ)
    (c : (TopCat.of X).SimplexCochain F n) :
    c ∈ (TopCat.of X).singularCoboundaries F n ↔
      c ∈ AlgebraicTopology.singularCoboundariesB ℤ X F n := by
  cases n with
  | zero => exact AddSubgroup.mem_bot.trans (Submodule.mem_bot ℤ).symm
  | succ m => exact Iff.rfl

/-- Two cocycles whose difference is a coboundary have the same class. -/
theorem mk_eq_mk_of_sub_mem (X : TopCat.{u}) (n : ℕ) (c c' : X.singularCocycles F n)
    (h : (c' : X.SimplexCochain F n) - c ∈ X.singularCoboundaries F n) :
    (QuotientAddGroup.mk c : X.singularCohomology F n) = QuotientAddGroup.mk c' := by
  refine QuotientAddGroup.eq.mpr (AddSubgroup.mem_addSubgroupOf.mpr ?_)
  rwa [AddSubgroup.coe_add, AddSubgroup.coe_neg, neg_add_eq_sub]

/-- Two cocycles of positive degree with the same class differ by a coboundary. -/
theorem exists_eq_add_coboundary (X : TopCat.{u}) (n : ℕ) (c c' : X.singularCocycles F (n + 1))
    (h : (QuotientAddGroup.mk c : X.singularCohomology F (n + 1)) = QuotientAddGroup.mk c') :
    ∃ η : X.SimplexCochain F n, (c' : X.SimplexCochain F (n + 1)) =
      (c : X.SimplexCochain F (n + 1)) + X.singularCoboundary F n η := by
  obtain ⟨η, hη⟩ : (-c + c' : X.singularCocycles F (n + 1)).1 ∈
      (X.singularCoboundary F n).range :=
    AddSubgroup.mem_addSubgroupOf.mp (QuotientAddGroup.eq.mp h)
  refine ⟨η, ?_⟩
  rw [hη]
  change (c' : X.SimplexCochain F (n + 1)) = c + (-(c : X.SimplexCochain F (n + 1)) + c')
  abel

/-- The pullback of a sum of cochains. -/
theorem pullCochain_add {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c c' : Y.SimplexCochain F n) :
    TopCat.pullCochain F f n (c + c') =
      TopCat.pullCochain F f n c + TopCat.pullCochain F f n c' :=
  rfl

/-- The pullback of a difference of cochains. -/
theorem pullCochain_sub {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c c' : Y.SimplexCochain F n) :
    TopCat.pullCochain F f n (c - c') =
      TopCat.pullCochain F f n c - TopCat.pullCochain F f n c' :=
  rfl

/-- The pullback of the negative of a cochain. -/
theorem pullCochain_neg {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (c : Y.SimplexCochain F n) :
    TopCat.pullCochain F f n (-c) = -TopCat.pullCochain F f n c :=
  rfl

/-- The pullback of a coboundary is a coboundary. -/
theorem pullCochain_mem_coboundaries {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (c : Y.SimplexCochain F (n + 1)) (hc : c ∈ Y.singularCoboundaries F (n + 1)) :
    TopCat.pullCochain F f (n + 1) c ∈ X.singularCoboundaries F (n + 1) := by
  obtain ⟨ψ, rfl⟩ := hc
  exact ⟨TopCat.pullCochain F f n ψ, (pullCochain_coboundary F f n ψ).symm⟩

/-! ### The point -/

/-- The map of a space to the point. -/
def toPoint (X : TopCat.{u}) : X ⟶ TopCat.of PUnit.{u + 1} :=
  TopCat.ofHom (ContinuousMap.const X PUnit.unit)

/-- The map of the point to a point `x` of a space. -/
def ofPoint {X : TopCat.{u}} (x : X) : TopCat.of PUnit.{u + 1} ⟶ X :=
  TopCat.ofHom (ContinuousMap.const PUnit.{u + 1} x)

/-- The point of a space, followed by the map to the point, is the identity. -/
theorem ofPoint_toPoint {X : TopCat.{u}} (x : X) :
    ofPoint x ≫ toPoint X = 𝟙 (TopCat.of PUnit.{u + 1}) :=
  rfl

/-- A cochain of positive degree on the point whose pullback to a nonempty space is a cocycle
pulls back to a coboundary. -/
theorem pullCochain_toPoint_mem_coboundaries {X : TopCat.{u}} (x : X) (n : ℕ)
    (c : (TopCat.of PUnit.{u + 1}).SimplexCochain F (n + 1))
    (hc : TopCat.pullCochain F (toPoint X) (n + 1) c ∈ X.singularCocycles F (n + 1)) :
    TopCat.pullCochain F (toPoint X) (n + 1) c ∈ X.singularCoboundaries F (n + 1) := by
  have : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
    inferInstanceAs (TotallyDisconnectedSpace PUnit.{u + 1})
  have h1 : c ∈ (TopCat.of PUnit.{u + 1}).singularCocycles F (n + 1) := by
    have h2 := pullCochain_mem_cocycles F (ofPoint x) (n + 1) _ hc
    rwa [← pullCochain_comp, ofPoint_toPoint, pullCochain_id] at h2
  exact pullCochain_mem_coboundaries F _ n c (mem_coboundaries_of_totallyDisconnected F _ n c h1)

/-! ### Cochains on a universal principal bundle -/

section Bundle

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (P : UniversalPrincipalBundle G)

/-- An orbit map followed by the projection is constant. -/
theorem orbit_proj (e₀ : P.E) (f : TopCat.of G ⟶ TopCat.of P.E) (hf : ∀ g : G, f g = g⁻¹ • e₀) :
    f ≫ P.proj = toPoint (TopCat.of G) ≫ ofPoint (P.proj e₀) := by
  ext g
  change P.proj (f g) = P.proj e₀
  rw [hf]
  exact Quotient.sound (MulAction.mem_orbit e₀ g⁻¹)

/-- If `δ β = p^* ω`, then the restriction of `β` to the orbit of `e₀` is a cocycle exactly when
`ω` vanishes on the singular simplex at the point `p e₀`. -/
theorem pullCochain_orbit_mem_cocycles_iff (e₀ : P.E) (f : TopCat.of G ⟶ TopCat.of P.E)
    (hf : ∀ g : G, f g = g⁻¹ • e₀) (n : ℕ) (ω : P.base.SimplexCochain F (n + 1))
    (β : (TopCat.of P.E).SimplexCochain F n)
    (hδ : (TopCat.of P.E).singularCoboundary F n β = TopCat.pullCochain F P.proj (n + 1) ω) :
    TopCat.pullCochain F f n β ∈ (TopCat.of G).singularCocycles F n ↔
      TopCat.pullCochain F (ofPoint (P.proj e₀)) (n + 1) ω = 0 := by
  have key : (TopCat.of G).singularCoboundary F n (TopCat.pullCochain F f n β) =
      TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1)
        (TopCat.pullCochain F (ofPoint (P.proj e₀)) (n + 1) ω) := by
    rw [← pullCochain_coboundary, hδ, ← pullCochain_comp, orbit_proj P e₀ f hf, pullCochain_comp]
  rw [AddMonoidHom.mem_ker, key]
  constructor
  · intro h
    have h2 := congrArg (TopCat.pullCochain F (ofPoint (1 : G)) (n + 1)) h
    rwa [← pullCochain_comp, ofPoint_toPoint, pullCochain_id] at h2
  · intro h
    rw [h]
    rfl

/-- Every cocycle `ω` of degree `n + 1` on the base is cohomologous to a cocycle whose pullback to
the total space is the coboundary of a cochain `β` that restricts to a cocycle on the orbit of
`e₀`. -/
theorem exists_transgression_cochain (e₀ : P.E) (f : TopCat.of G ⟶ TopCat.of P.E)
    (hf : ∀ g : G, f g = g⁻¹ • e₀) (n : ℕ) (ω : P.base.SimplexCochain F (n + 1))
    (hω : ω ∈ P.base.singularCocycles F (n + 1)) :
    ∃ (η : P.base.SimplexCochain F n) (β : (TopCat.of P.E).SimplexCochain F n),
      (TopCat.of P.E).singularCoboundary F n β =
        TopCat.pullCochain F P.proj (n + 1) (ω + P.base.singularCoboundary F n η) ∧
      TopCat.pullCochain F f n β ∈ (TopCat.of G).singularCocycles F n := by
  have : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
    inferInstanceAs (TotallyDisconnectedSpace PUnit.{u + 1})
  obtain ⟨θ, hθ⟩ := pullCochain_mem_coboundaries_of_totallyDisconnected F
    (ofPoint (P.proj e₀)) n ω hω
  let η : P.base.SimplexCochain F n := -TopCat.pullCochain F (toPoint P.base) n θ
  have hω' : ω + P.base.singularCoboundary F n η ∈ P.base.singularCocycles F (n + 1) :=
    AddSubgroup.add_mem _ hω (AddMonoidHom.mem_ker.mpr (coboundary_coboundary F _ n η))
  obtain ⟨β, hβ⟩ := mem_coboundaries_of_contractibleSpace F (TopCat.of P.E) n _
    (pullCochain_mem_cocycles F P.proj (n + 1) _ hω')
  refine ⟨η, β, hβ, ?_⟩
  have hη : TopCat.pullCochain F (ofPoint (P.proj e₀)) n η = -θ := by
    change -(TopCat.pullCochain F (ofPoint (P.proj e₀)) n
      (TopCat.pullCochain F (toPoint P.base) n θ)) = -θ
    rw [← pullCochain_comp, ofPoint_toPoint, pullCochain_id]
  have hj : TopCat.pullCochain F (ofPoint (P.proj e₀)) (n + 1)
      (ω + P.base.singularCoboundary F n η) = 0 := by
    rw [pullCochain_add, pullCochain_coboundary, hη, ← hθ, map_neg, add_neg_cancel]
  rw [AddMonoidHom.mem_ker, ← pullCochain_coboundary, hβ, ← pullCochain_comp,
    orbit_proj P e₀ f hf, pullCochain_comp, hj]
  rfl

/-- Uniqueness of the transgression on cochains, in positive degrees: if `δ β = p^* ω` and
`δ β' = p^* ω'` for cohomologous `ω` and `ω'`, and `β`, `β'` restrict to cocycles on the orbit of
`e₀`, then these restrictions differ by a coboundary. -/
theorem pullCochain_sub_mem_coboundaries (e₀ : P.E) (f : TopCat.of G ⟶ TopCat.of P.E)
    (hf : ∀ g : G, f g = g⁻¹ • e₀) (n : ℕ) (ω : P.base.SimplexCochain F (n + 2))
    (η : P.base.SimplexCochain F (n + 1)) (β β' : (TopCat.of P.E).SimplexCochain F (n + 1))
    (hδ : (TopCat.of P.E).singularCoboundary F (n + 1) β =
      TopCat.pullCochain F P.proj (n + 2) ω)
    (hδ' : (TopCat.of P.E).singularCoboundary F (n + 1) β' =
      TopCat.pullCochain F P.proj (n + 2) (ω + P.base.singularCoboundary F (n + 1) η))
    (hβ : TopCat.pullCochain F f (n + 1) β ∈ (TopCat.of G).singularCocycles F (n + 1))
    (hβ' : TopCat.pullCochain F f (n + 1) β' ∈ (TopCat.of G).singularCocycles F (n + 1)) :
    TopCat.pullCochain F f (n + 1) β' - TopCat.pullCochain F f (n + 1) β ∈
      (TopCat.of G).singularCoboundaries F (n + 1) := by
  have hγ : β' - β - TopCat.pullCochain F P.proj (n + 1) η ∈
      (TopCat.of P.E).singularCocycles F (n + 1) := by
    rw [AddMonoidHom.mem_ker, map_sub, map_sub, hδ, hδ', ← pullCochain_coboundary,
      pullCochain_add]
    abel
  obtain ⟨κ, hκ⟩ := mem_coboundaries_of_contractibleSpace F (TopCat.of P.E) n _ hγ
  have hsplit : TopCat.pullCochain F f (n + 1) β' - TopCat.pullCochain F f (n + 1) β =
      (TopCat.of G).singularCoboundary F n (TopCat.pullCochain F f n κ) +
        TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1)
          (TopCat.pullCochain F (ofPoint (P.proj e₀)) (n + 1) η) := by
    rw [← pullCochain_coboundary, hκ, ← pullCochain_comp, ← orbit_proj P e₀ f hf,
      pullCochain_comp, pullCochain_sub, pullCochain_sub]
    abel
  have hcoc : TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1)
      (TopCat.pullCochain F (ofPoint (P.proj e₀)) (n + 1) η) ∈
        (TopCat.of G).singularCocycles F (n + 1) := by
    have h := AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hβ' hβ) (AddMonoidHom.mem_ker.mpr
      (coboundary_coboundary F _ n (TopCat.pullCochain F f n κ)))
    rwa [hsplit, add_sub_cancel_left] at h
  rw [hsplit]
  exact AddSubgroup.add_mem _ ⟨_, rfl⟩ (pullCochain_toPoint_mem_coboundaries F (1 : G) n _ hcoc)

/-- Degree `0`: if `δ β = p^* ω` and `δ β' = p^* ω'` for cohomologous `ω` and `ω'`, then the
restrictions of `β` and `β'` to the orbit of `e₀` differ by a constant function. -/
theorem exists_pullCochain_sub_eq_const (e₀ : P.E) (f : TopCat.of G ⟶ TopCat.of P.E)
    (hf : ∀ g : G, f g = g⁻¹ • e₀) (ω : P.base.SimplexCochain F 1)
    (η : P.base.SimplexCochain F 0) (β β' : (TopCat.of P.E).SimplexCochain F 0)
    (hδ : (TopCat.of P.E).singularCoboundary F 0 β = TopCat.pullCochain F P.proj 1 ω)
    (hδ' : (TopCat.of P.E).singularCoboundary F 0 β' =
      TopCat.pullCochain F P.proj 1 (ω + P.base.singularCoboundary F 0 η)) :
    ∃ k : F, TopCat.pullCochain F f 0 β' - TopCat.pullCochain F f 0 β = fun _ => k := by
  have hγ : (TopCat.of P.E).singularCoboundary F 0
      (β' - β - TopCat.pullCochain F P.proj 0 η) = 0 := by
    rw [map_sub, map_sub, hδ, hδ', ← pullCochain_coboundary, pullCochain_add]
    abel
  refine ⟨(β' - β - TopCat.pullCochain F P.proj 0 η) (TopCat.toSSetObj₀Equiv.symm e₀) +
    η (TopCat.toSSetObj₀Equiv.symm (P.proj e₀)), funext fun σ => ?_⟩
  obtain ⟨g, rfl⟩ := TopCat.toSSetObj₀Equiv.symm.surjective σ
  have h1 := apply_eq_of_coboundary_eq_zero F _ hγ (g⁻¹ • e₀) e₀
  change β' ((TopCat.toSSet.map f).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm g)) -
    β ((TopCat.toSSet.map f).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm g)) = _
  rw [map_obj₀, hf, ← h1]
  change _ = β' (TopCat.toSSetObj₀Equiv.symm (g⁻¹ • e₀)) -
    β (TopCat.toSSetObj₀Equiv.symm (g⁻¹ • e₀)) -
    η ((TopCat.toSSet.map P.proj).app (op ⦋0⦌) (TopCat.toSSetObj₀Equiv.symm (g⁻¹ • e₀))) +
    η (TopCat.toSSetObj₀Equiv.symm (P.proj e₀))
  rw [map_obj₀]
  have hp : P.proj (g⁻¹ • e₀) = P.proj e₀ := Quotient.sound (MulAction.mem_orbit e₀ g⁻¹)
  rw [hp]
  abel

/-- The right action map `G × E → E`, `(g, e) ↦ g⁻¹ • e`. -/
def actionMap : TopCat.of (G × P.E) ⟶ TopCat.of P.E :=
  TopCat.ofHom ⟨fun q => q.1⁻¹ • q.2, continuous_fst.inv.smul continuous_snd⟩

/-- The projection `G × E → E`. -/
def sndMap : TopCat.of (G × P.E) ⟶ TopCat.of P.E :=
  TopCat.ofHom ContinuousMap.snd

/-- The inclusion `g ↦ (g, e)` of `G` in `G × E`. -/
def slice (e : P.E) : C(G, G × P.E) :=
  (ContinuousMap.id G).prodMk (ContinuousMap.const G e)

/-- The action map and the projection `G × E → E` agree on the base. -/
theorem actionMap_proj : actionMap P ≫ P.proj = sndMap P ≫ P.proj := by
  ext q
  exact Quotient.sound (MulAction.mem_orbit q.2 q.1⁻¹)

/-- The slices of `G × E` at two points of `E` are homotopic. -/
def sliceHomotopy (e₀ e₁ : P.E) : (slice P e₀).Homotopy (slice P e₁) :=
  (ContinuousMap.Homotopy.refl (ContinuousMap.id G)).prodMk
    (PathConnectedSpace.somePath e₀ e₁).toHomotopyConst

/-- If the coboundary of a cochain `β` on the total space is pulled back from the base, then the
restrictions of `β` to two orbits differ by a coboundary and the pullback of a cochain on the
point: the difference of the values of `β` at the two constant simplices. -/
theorem pullCochain_orbit_sub_mem_coboundaries (e₀ e₁ : P.E) (f₀ f₁ : TopCat.of G ⟶ TopCat.of P.E)
    (hf₀ : ∀ g : G, f₀ g = g⁻¹ • e₀) (hf₁ : ∀ g : G, f₁ g = g⁻¹ • e₁) (n : ℕ)
    (ω : P.base.SimplexCochain F (n + 1)) (β : (TopCat.of P.E).SimplexCochain F n)
    (hδ : (TopCat.of P.E).singularCoboundary F n β = TopCat.pullCochain F P.proj (n + 1) ω) :
    TopCat.pullCochain F f₀ n β - TopCat.pullCochain F f₁ n β -
        TopCat.pullCochain F (toPoint (TopCat.of G)) n
          (TopCat.pullCochain F (ofPoint e₀) n β - TopCat.pullCochain F (ofPoint e₁) n β) ∈
      (TopCat.of G).singularCoboundaries F n := by
  let ζ : (TopCat.of (G × P.E)).SimplexCochain F n :=
    TopCat.pullCochain F (actionMap P) n β - TopCat.pullCochain F (sndMap P) n β
  have hζ : ζ ∈ AlgebraicTopology.singularCocyclesB ℤ (G × P.E) F n := by
    change (TopCat.of (G × P.E)).singularCoboundary F n ζ = 0
    rw [map_sub, ← pullCochain_coboundary, ← pullCochain_coboundary, hδ, ← pullCochain_comp,
      ← pullCochain_comp, actionMap_proj, sub_self]
  have key := (mem_coboundaries_iff F G n _).mpr
    (AlgebraicTopology.singularCochainMap_sub_mem_singularCoboundaries ℤ F n
      (sliceHomotopy P e₀ e₁) ⟨ζ, hζ⟩)
  have h0 : TopCat.ofHom (slice P e₀) ≫ actionMap P = f₀ := by
    ext g
    exact (hf₀ g).symm
  have h1 : TopCat.ofHom (slice P e₁) ≫ actionMap P = f₁ := by
    ext g
    exact (hf₁ g).symm
  have hs (e : P.E) : TopCat.ofHom (slice P e) ≫ sndMap P =
      toPoint (TopCat.of G) ≫ ofPoint e := rfl
  have hpull (e : P.E) : AlgebraicTopology.singularCochainMap ℤ F n (slice P e) ζ =
      TopCat.pullCochain F (TopCat.ofHom (slice P e) ≫ actionMap P) n β -
        TopCat.pullCochain F (TopCat.ofHom (slice P e) ≫ sndMap P) n β := by
    rw [pullCochain_comp, pullCochain_comp]
    rfl
  rw [hpull, hpull, h0, h1, hs, hs, pullCochain_comp, pullCochain_comp] at key
  have heq : TopCat.pullCochain F f₀ n β - TopCat.pullCochain F f₁ n β -
      TopCat.pullCochain F (toPoint (TopCat.of G)) n
        (TopCat.pullCochain F (ofPoint e₀) n β - TopCat.pullCochain F (ofPoint e₁) n β) =
      TopCat.pullCochain F f₀ n β - TopCat.pullCochain F (toPoint (TopCat.of G)) n
          (TopCat.pullCochain F (ofPoint e₀) n β) -
        (TopCat.pullCochain F f₁ n β - TopCat.pullCochain F (toPoint (TopCat.of G)) n
          (TopCat.pullCochain F (ofPoint e₁) n β)) := by
    rw [pullCochain_sub]
    abel
  rw [heq]
  exact key

/-- Change of the base point, in positive degrees: a pair `(ω, β)` with `δ β = p^* ω` and `β` a
cocycle on the orbit of `e₀` gives such a pair for the orbit of `e₁`, with a cohomologous cocycle
on the base and a cohomologous restriction to the orbit. -/
theorem exists_transgression_cochain_at (e₀ e₁ : P.E) (f₀ f₁ : TopCat.of G ⟶ TopCat.of P.E)
    (hf₀ : ∀ g : G, f₀ g = g⁻¹ • e₀) (hf₁ : ∀ g : G, f₁ g = g⁻¹ • e₁) (n : ℕ)
    (ω : P.base.SimplexCochain F (n + 2)) (hω : ω ∈ P.base.singularCocycles F (n + 2))
    (β : (TopCat.of P.E).SimplexCochain F (n + 1))
    (hδ : (TopCat.of P.E).singularCoboundary F (n + 1) β =
      TopCat.pullCochain F P.proj (n + 2) ω)
    (hβ : TopCat.pullCochain F f₀ (n + 1) β ∈ (TopCat.of G).singularCocycles F (n + 1)) :
    ∃ (η : P.base.SimplexCochain F (n + 1)) (β₁ : (TopCat.of P.E).SimplexCochain F (n + 1)),
      (TopCat.of P.E).singularCoboundary F (n + 1) β₁ =
        TopCat.pullCochain F P.proj (n + 2) (ω + P.base.singularCoboundary F (n + 1) η) ∧
      TopCat.pullCochain F f₁ (n + 1) β₁ ∈ (TopCat.of G).singularCocycles F (n + 1) ∧
      TopCat.pullCochain F f₁ (n + 1) β₁ - TopCat.pullCochain F f₀ (n + 1) β ∈
        (TopCat.of G).singularCoboundaries F (n + 1) := by
  have : TotallyDisconnectedSpace (TopCat.of PUnit.{u + 1}) :=
    inferInstanceAs (TotallyDisconnectedSpace PUnit.{u + 1})
  obtain ⟨θ, hθ⟩ := pullCochain_mem_coboundaries_of_totallyDisconnected F
    (ofPoint (P.proj e₁)) (n + 1) ω hω
  let η : P.base.SimplexCochain F (n + 1) := -TopCat.pullCochain F (toPoint P.base) (n + 1) θ
  let β₁ : (TopCat.of P.E).SimplexCochain F (n + 1) :=
    β + TopCat.pullCochain F P.proj (n + 1) η
  have hδ₁ : (TopCat.of P.E).singularCoboundary F (n + 1) β₁ =
      TopCat.pullCochain F P.proj (n + 2) (ω + P.base.singularCoboundary F (n + 1) η) := by
    rw [map_add, hδ, ← pullCochain_coboundary, pullCochain_add]
  have hη : TopCat.pullCochain F (ofPoint (P.proj e₁)) (n + 1) η = -θ := by
    change -(TopCat.pullCochain F (ofPoint (P.proj e₁)) (n + 1)
      (TopCat.pullCochain F (toPoint P.base) (n + 1) θ)) = -θ
    rw [← pullCochain_comp, ofPoint_toPoint, pullCochain_id]
  have hj : TopCat.pullCochain F (ofPoint (P.proj e₁)) (n + 2)
      (ω + P.base.singularCoboundary F (n + 1) η) = 0 := by
    rw [pullCochain_add, pullCochain_coboundary, hη, ← hθ, map_neg, add_neg_cancel]
  have hβ₁ : TopCat.pullCochain F f₁ (n + 1) β₁ ∈ (TopCat.of G).singularCocycles F (n + 1) := by
    rw [AddMonoidHom.mem_ker, ← pullCochain_coboundary, hδ₁, ← pullCochain_comp,
      orbit_proj P e₁ f₁ hf₁, pullCochain_comp, hj]
    rfl
  refine ⟨η, β₁, hδ₁, hβ₁, ?_⟩
  obtain ⟨χ, hχ⟩ := pullCochain_orbit_sub_mem_coboundaries F P e₀ e₁ f₀ f₁ hf₀ hf₁ (n + 1) ω β hδ
  let μ : (TopCat.of PUnit.{u + 1}).SimplexCochain F (n + 1) :=
    TopCat.pullCochain F (ofPoint e₁) (n + 1) β - TopCat.pullCochain F (ofPoint e₀) (n + 1) β - θ
  have hsplit : TopCat.pullCochain F f₁ (n + 1) β₁ - TopCat.pullCochain F f₀ (n + 1) β =
      TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1) μ -
        (TopCat.of G).singularCoboundary F n χ := by
    have h1 : TopCat.pullCochain F f₁ (n + 1) (TopCat.pullCochain F P.proj (n + 1) η) =
        -TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1) θ := by
      rw [← pullCochain_comp, orbit_proj P e₁ f₁ hf₁, pullCochain_comp, hη]
      rfl
    rw [hχ, pullCochain_add, h1]
    change _ = TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1)
        (TopCat.pullCochain F (ofPoint e₁) (n + 1) β) -
      TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1)
        (TopCat.pullCochain F (ofPoint e₀) (n + 1) β) -
      TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1) θ - _
    rw [pullCochain_sub]
    abel
  have hcoc : TopCat.pullCochain F (toPoint (TopCat.of G)) (n + 1) μ ∈
      (TopCat.of G).singularCocycles F (n + 1) := by
    have h := AddSubgroup.add_mem _ (AddSubgroup.sub_mem _ hβ₁ hβ) (AddMonoidHom.mem_ker.mpr
      (coboundary_coboundary F _ n χ))
    rwa [hsplit, sub_add_cancel] at h
  rw [hsplit]
  exact AddSubgroup.sub_mem _ (pullCochain_toPoint_mem_coboundaries F (1 : G) n _ hcoc) ⟨_, rfl⟩

end Bundle

end TransgressionCochains
