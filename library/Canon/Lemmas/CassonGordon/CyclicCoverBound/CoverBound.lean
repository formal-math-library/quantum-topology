/-
The signature bound from an acyclic end and a branch set with acyclic tubes.
-/
import Canon.Lemmas.CassonGordon.CyclicCoverBound.CyclicComponents
import Canon.Lemmas.CassonGordon.CyclicCoverBound.EndDefect

/-!
# The bound for a cyclic cover of a branched cover

Let the open piece `U` of a closed oriented `4`-manifold have a primitively acyclic end and
contain, with the same cohomology, the union of an open set `U₀` with an infinite cyclic covering
whose cohomology has finite dimension and an open set `B` without higher cohomology (a branch set
need not have a tubular neighbourhood, but one square of it does), which meets `U₀` in a set with
primitive cohomology of dimension at most `φ(N)` in degree one and none above.  On the primitive
classes supported in `U` the signature is then at most `φ(N)` in absolute value.

## Main results

* `CassonGordon.primitiveEquivOfHomeomorph`: primitive parts along an equivariant homeomorphism.
* `CassonGordon.natAbs_signatureOn_primitive_le_of_end`: the bound.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology Set CyclicCovering Module Submodule

noncomputable section

namespace CassonGordon

/-- An equivariant homeomorphism identifies the primitive parts. -/
def primitiveEquivOfHomeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {fA : C(A, A)} {fB : C(B, B)} (h : A ≃ₜ B) (hh : ∀ a, h (fA a) = fB (h a)) (N k : ℕ) :
    primitivePart N (singularCohomologyB.map ℚ ℚ k fB) ≃ₗ[ℚ]
      primitivePart N (singularCohomologyB.map ℚ ℚ k fA) :=
  LinearEquiv.ofLinearMap
    ((singularCohomologyB.map ℚ ℚ k (h : C(A, B))).restrict fun _ hx =>
      apply_mem_primitivePart _ (map_map_comm (fun a => hh a) k) hx)
    ((singularCohomologyB.map ℚ ℚ k (h.symm : C(B, A))).restrict fun _ hx =>
      apply_mem_primitivePart _ (map_map_comm (fun b => h.injective (by
        simp [hh] : h (h.symm (fB b)) = h (fA (h.symm b)))) k) hx)
    (LinearMap.ext fun x => Subtype.ext <| by
      show singularCohomologyB.map ℚ ℚ k (h : C(A, B))
        (singularCohomologyB.map ℚ ℚ k (h.symm : C(B, A)) x.1) = x.1
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (h.symm : C(B, A)).comp (h : C(A, B)) = ContinuousMap.id A from
          ContinuousMap.ext h.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply])
    (LinearMap.ext fun x => Subtype.ext <| by
      show singularCohomologyB.map ℚ ℚ k (h.symm : C(B, A))
        (singularCohomologyB.map ℚ ℚ k (h : C(A, B)) x.1) = x.1
      rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
        show (h : C(A, B)).comp (h.symm : C(B, A)) = ContinuousMap.id B from
          ContinuousMap.ext h.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply])

/-- An equivariant bijection identifies the primitive parts. -/
def primitiveEquivOfBijective {V W : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {T : Module.End ℚ V} {T' : Module.End ℚ W} (f : V →ₗ[ℚ] W)
    (hf : ∀ x, f (T x) = T' (f x)) (hbij : Function.Bijective f) (N : ℕ) :
    primitivePart N T ≃ₗ[ℚ] primitivePart N T' :=
  LinearEquiv.ofBijective (f.restrict fun _ hx => apply_mem_primitivePart f hf hx)
    ⟨fun x y h => Subtype.ext (hbij.1 (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := hbij.2 y.1
      refine ⟨⟨x, LinearMap.mem_ker.2 (hbij.1 ?_)⟩, Subtype.ext hx⟩
      rw [apply_aeval_of_comm f hf, hx, map_zero]
      exact LinearMap.mem_ker.1 y.2⟩

/-- A homeomorphism carries the vanishing of cohomology. -/
theorem subsingleton_of_homeomorph {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    (h : A ≃ₜ B) {k : ℕ} [Subsingleton (singularCohomologyB ℚ B ℚ k)] :
    Subsingleton (singularCohomologyB ℚ A ℚ k) := by
  refine Function.Surjective.subsingleton (f := singularCohomologyB.map ℚ ℚ k (h : C(A, B)))
    fun x => ⟨singularCohomologyB.map ℚ ℚ k (h.symm : C(B, A)) x, ?_⟩
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
    show (h.symm : C(B, A)).comp (h : C(A, B)) = ContinuousMap.id A from
      ContinuousMap.ext h.symm_apply_apply, singularCohomologyB.map_id, LinearMap.id_apply]

/-- A subset of `U` as a subspace of `U`. -/
def preimageValHomeomorph {X : Type} [TopologicalSpace X] {U S : Set X} (h : S ⊆ U) :
    ↥(Subtype.val ⁻¹' S : Set ↥U) ≃ₜ ↥S where
  toFun y := ⟨y.1.1, y.2⟩
  invFun y := ⟨⟨y.1, h y.2⟩, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

variable {E X : Type} [TopologicalSpace E] [T2Space E] [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [AddAction ℤ E] {U₀ : Set X} {p : E → ↥U₀}
  (hp : IsAddQuotientCoveringMap p ℤ) {N : ℕ} (hN : 0 < N) {G : C(E, E)} {g₀ : C(↥U₀, ↥U₀)}
  {O : singularChain X 4 → X → Prop}

include hp hN in
/-- **An isotropic subspace.**  The primitive classes supported in `U` have an invariant isotropic
subspace above their radical of twice whose dimension the dimensions of both exceed by at most
`φ(N)` and the defect of the end. -/
theorem exists_isotropic_of_end (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hgN : ∀ x, (g : X → X)^[N] x = x)
    (hG : ∀ e, (G : E → E)^[N] e = e) (hGp : ∀ e, p (G e) = g₀ (p e))
    (hGd : ∀ e, G ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ G e) (hg₀g : ∀ y, (g₀ y : X) = g y)
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 2)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 3)]
    (hE₀ : primitivePart N (singularCohomologyB.map ℚ ℚ 0 G) = ⊥)
    {U B : Set X} (hU : IsOpen U) (hgU : g ⁻¹' U = U) (hU₀ : IsOpen U₀) (hB : IsOpen B)
    (hsub : U₀ ∪ B ⊆ U)
    (hbij : ∀ k, Function.Bijective (singularCohomologyB.map ℚ ℚ k (inclusionMap hsub)))
    {η : ℕ} (hend : HasPrimitiveEnd g N η U)
    {gU : C(↥U, ↥U)} (hgUval : ∀ y, (gU y : X) = g y)
    (hU0 : primitivePart N (singularCohomologyB.map ℚ ℚ 0 gU) = ⊥)
    {gB : C(↥B, ↥B)} (hgB : ∀ y, (gB y : X) = g y)
    [Subsingleton (singularCohomologyB ℚ ↥B ℚ 1)] [Subsingleton (singularCohomologyB ℚ ↥B ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ ↥B ℚ 3)]
    {gI : C(↥(U₀ ∩ B), ↥(U₀ ∩ B))} (hgI : ∀ y, (gI y : X) = g y)
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 0 gI))]
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gI))]
    (hI : finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gI)) ≤ N.totient)
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 3)]
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 4)] :
    ∃ I ≤ classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
      (∀ x ∈ I, singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)) x ∈ I) ∧
      I ≤ (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal I ∧
      classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          (Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).orthogonal
            (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))) =
        classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) ∧
      classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
          LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) ≤ I ∧
      finrank ℚ ↥(classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))) +
          finrank ℚ ↥(classesIn U 2 ⊓
            primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
              LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U))) ≤
        N.totient + η + 2 * finrank ℚ I := by
  have hU₀U : U₀ ⊆ U := subset_union_left.trans hsub
  have hiter : ∀ {S : Set X} {f : C(↥S, ↥S)}, (∀ y, (f y : X) = g y) →
      ∀ y, (f : ↥S → ↥S)^[N] y = y := fun {S f} hf y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) hf N).eq y).trans (hgN _))
  -- the union `W` has the cohomology of `U`
  have hgW : ∀ y : ↥(U₀ ∪ B), g y ∈ U₀ ∪ B := fun y =>
    y.2.imp (fun h => hg₀g ⟨y, h⟩ ▸ (g₀ ⟨y, h⟩).2) fun h => hgB ⟨y, h⟩ ▸ (gB ⟨y, h⟩).2
  let gW : C(↥(U₀ ∪ B), ↥(U₀ ∪ B)) :=
    ⟨fun y => ⟨g y, hgW y⟩, (g.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hgWval : ∀ y, (gW y : X) = g y := fun _ => rfl
  let ρ := fun k => singularCohomologyB.map ℚ ℚ k (inclusionMap hsub)
  have hρ : ∀ k c, ρ k (singularCohomologyB.map ℚ ℚ k gU c) =
      singularCohomologyB.map ℚ ℚ k gW (ρ k c) := fun k =>
    map_map_comm (fun y => (Subtype.ext ((hgWval y).trans (hgUval (inclusionMap hsub y)).symm) :
      inclusionMap hsub (gW y) = gU (inclusionMap hsub y))) k
  let eW := fun k => primitiveEquivOfBijective (ρ k) (hρ k) (hbij k) N
  -- the two open sets inside `W`
  let U₁ : Set ↥(U₀ ∪ B) := Subtype.val ⁻¹' U₀
  let V₁ : Set ↥(U₀ ∪ B) := Subtype.val ⁻¹' B
  let h₀ : ↥U₁ ≃ₜ ↥U₀ := preimageValHomeomorph subset_union_left
  let hb : ↥V₁ ≃ₜ ↥B := preimageValHomeomorph subset_union_right
  let hi : ↥(U₁ ∩ V₁) ≃ₜ ↥(U₀ ∩ B) :=
    preimageValHomeomorph (inter_subset_left.trans subset_union_left)
  let f₁ : C(↥U₁, ↥U₁) := ((h₀.symm : C(↥U₀, ↥U₁)).comp g₀).comp (h₀ : C(↥U₁, ↥U₀))
  let fV : C(↥V₁, ↥V₁) := ((hb.symm : C(↥B, ↥V₁)).comp gB).comp (hb : C(↥V₁, ↥B))
  let fI : C(↥(U₁ ∩ V₁), ↥(U₁ ∩ V₁)) :=
    ((hi.symm : C(↥(U₀ ∩ B), ↥(U₁ ∩ V₁))).comp gI).comp (hi : C(↥(U₁ ∩ V₁), ↥(U₀ ∩ B)))
  have eU : ∀ y, (f₁ y : ↥(U₀ ∪ B)) = gW y := fun y => Subtype.ext (hg₀g _)
  have eV : ∀ y, (fV y : ↥(U₀ ∪ B)) = gW y := fun y => Subtype.ext (hgB _)
  have eI : ∀ y, (fI y : ↥(U₀ ∪ B)) = gW y := fun y => Subtype.ext (hgI _)
  have hU₁ : IsOpen U₁ := hU₀.preimage continuous_subtype_val
  have hV₁ : IsOpen V₁ := hB.preimage continuous_subtype_val
  have hUV : U₁ ∪ V₁ = univ := eq_univ_of_forall fun y => y.2
  have := subsingleton_of_homeomorph hb (k := 1)
  have := subsingleton_of_homeomorph hb (k := 2)
  have := subsingleton_of_homeomorph hb (k := 3)
  have := subsingleton_of_homeomorph hi (k := 2)
  have := subsingleton_of_homeomorph hi (k := 3)
  have := subsingleton_of_homeomorph hi (k := 4)
  let e₀ := fun k => primitiveEquivOfHomeomorph h₀ (fA := f₁) (fB := g₀)
    (fun a => h₀.apply_symm_apply _) N k
  let eI' := fun k => primitiveEquivOfHomeomorph hi (fA := fI) (fB := gI)
    (fun a => hi.apply_symm_apply _) N k
  have hgUN := hiter hgWval
  have hfIN : ∀ y, (fI : ↥(U₁ ∩ V₁) → ↥(U₁ ∩ V₁))^[N] y = y := fun y =>
    Subtype.ext (((Function.Semiconj.iterate_right (f := Subtype.val) eI N).eq y).trans (hgUN _))
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 0 fI)) :=
    Module.Finite.equiv (eI' 0)
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 fI)) :=
    Module.Finite.equiv (eI' 1)
  -- the primitive part of degree one of `U₀` injects into that of the covering space
  have hinj₁ : Function.Injective ((singularCohomologyB.map ℚ ℚ 1 (proj hp)).domRestrict
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀))) := by
    refine (injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext ?_
    have h := exists_wangConnecting_eq hp hN hG hGp hGd y.2 hy
    rwa [hE₀, Submodule.map_bot, Submodule.mem_bot] at h
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 g₀)) :=
    Module.Finite.of_injective _ hinj₁
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 f₁)) :=
    Module.Finite.equiv (e₀ 1)
  -- so does that of `W`, up to the connecting images of degree zero
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gW)) := by
    obtain ⟨δ, hδ⟩ := exists_mayerVietorisConnecting hU₁ hV₁ hUV 0
    let r := singularCohomologyB.map ℚ ℚ 1 (subsetInclusion U₁)
    let P := primitivePart N (singularCohomologyB.map ℚ ℚ 1 gW)
    have hδf : ∀ c, δ (singularCohomologyB.map ℚ ℚ 0 fI c) =
        singularCohomologyB.map ℚ ℚ 1 gW (δ c) := fun c =>
      (hδ _ _).1 (((hδ c _).2 rfl).map gW f₁ fV fI (ContinuousMap.ext eU) (ContinuousMap.ext eV)
        (ContinuousMap.ext fun z => Subtype.ext ((eU _).trans (eI z).symm))
        (ContinuousMap.ext fun z => Subtype.ext ((eV _).trans (eI z).symm)))
    have h1 : P.map r ≤ primitivePart N (singularCohomologyB.map ℚ ℚ 1 f₁) :=
      Submodule.map_le_iff_le_comap.2 fun y hy => apply_mem_primitivePart r (map_map_comm eU 1) hy
    have h2 : P ⊓ LinearMap.ker r ≤
        (primitivePart N (singularCohomologyB.map ℚ ℚ 0 fI)).map δ := fun y hy => by
      obtain ⟨c, hc⟩ := IsMayerVietorisLift.exists_right (U := U₁) (V := V₁) y hy.2
        (Subsingleton.elim _ _)
      rw [← primitivePart_inf_range hN (map_pow_eq_one hfIN 0) δ hδf]
      exact ⟨hy.1, c, (hδ _ _).1 hc⟩
    have : FiniteDimensional ℚ ↥(P.map r) := Submodule.finiteDimensional_of_le h1
    have : FiniteDimensional ℚ ↥(P ⊓ LinearMap.ker r) := Submodule.finiteDimensional_of_le h2
    exact Module.Finite.iff_fg.2 <| Submodule.fg_of_fg_map_of_fg_inf_ker r
      (Module.Finite.iff_fg.1 inferInstance) (Module.Finite.iff_fg.1 inferInstance)
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gU)) :=
    Module.Finite.equiv (eW 1).symm
  -- the homeomorphism of `U`
  let gU' : ↥U ≃ₜ ↥U := g.subtype fun x => (Set.ext_iff.1 hgU x).symm
  have hgU' : ∀ y, gU' y = gU y := fun y => Subtype.ext (hgUval y).symm
  have h4U := primitive_four_eq_bot hN hgN hgUval hgU' hO hgO hU hU0
  have h4 : primitivePart N (singularCohomologyB.map ℚ ℚ 4 g₀) = ⊥ := by
    have hle := exists_map_subsetInclusion_eq hN hgUN hU₁ hV₁ hUV eU (k := 4)
    have h4W : primitivePart N (singularCohomologyB.map ℚ ℚ 4 gW) = ⊥ :=
      (Submodule.eq_bot_iff _).2 fun y hy => by
        obtain ⟨⟨z, hz⟩, hze⟩ := (eW 4).surjective ⟨y, hy⟩
        rw [h4U, Submodule.mem_bot] at hz
        exact (congrArg Subtype.val hze).symm.trans ((congrArg (ρ 4) hz).trans (map_zero _))
    rw [h4W, Submodule.map_bot, le_bot_iff] at hle
    have := (e₀ 4).toEquiv.subsingleton_congr.2 ((Submodule.eq_bot_iff _).1 hle |> fun h =>
      ⟨fun a b => Subtype.ext ((h a a.2).trans (h b b.2).symm)⟩)
    exact (Submodule.eq_bot_iff _).2 fun y hy =>
      congrArg Subtype.val (Subsingleton.elim (⟨y, hy⟩ : primitivePart N _) 0)
  let A := classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X)))
  let rU := singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)
  let r₀ := singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₀)
  let r₂ := singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U₁)
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hres : ∀ x, singularCohomologyB.map ℚ ℚ 2 (h₀ : C(↥U₁, ↥U₀)) (r₀ x) = r₂ (ρ 2 (rU x)) :=
    fun x => by
    simp only [ρ, r₂, rU, r₀, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
    rfl
  -- the primitive parts of degree three are finite dimensional
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀)) := by
    let P := primitivePart N (singularCohomologyB.map ℚ ℚ 3 g₀)
    let π := singularCohomologyB.map ℚ ℚ 3 (proj hp)
    have hk : P ⊓ LinearMap.ker π ≤
        (primitivePart N (singularCohomologyB.map ℚ ℚ 2 G)).map (wangConnecting hp 2) :=
      fun y hy => exists_wangConnecting_eq hp hN hG hGp hGd hy.1 hy.2
    have : FiniteDimensional ℚ ↥(P ⊓ LinearMap.ker π) := Submodule.finiteDimensional_of_le hk
    exact Module.Finite.iff_fg.2 <| Submodule.fg_of_fg_map_of_fg_inf_ker π
      (Module.Finite.iff_fg.1 inferInstance) (Module.Finite.iff_fg.1 inferInstance)
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 f₁)) :=
    Module.Finite.equiv (e₀ 3)
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 gW)) :=
    Module.Finite.of_injective ((singularCohomologyB.map ℚ ℚ 3 (subsetInclusion U₁)).restrict
      fun _ hy => apply_mem_primitivePart _ (map_map_comm eU 3) hy : _ →ₗ[ℚ]
        primitivePart N (singularCohomologyB.map ℚ ℚ 3 f₁))
      ((injective_iff_map_eq_zero _).2 fun y hy => Subtype.ext
        (eq_zero_of_map_subsetInclusion_eq_zero hU₁ hV₁ hUV (congrArg Subtype.val hy)))
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 3 gU)) :=
    Module.Finite.equiv (eW 3).symm
  obtain ⟨hfd₂, hdef⟩ :=
    finrank_primitive_one_add_two_le hN hgN hgUval hgU' hO hgO hend hU hgU
  -- degree two of `U₀` is the image of degree two of `U`
  let res := (singularCohomologyB.map ℚ ℚ 2 (h₀.symm : C(↥U₀, ↥U₁))).comp (r₂.comp (ρ 2))
  have hres₀ : ∀ x, res (rU x) = r₀ x := fun x => by
    show singularCohomologyB.map ℚ ℚ 2 (h₀.symm : C(↥U₀, ↥U₁)) (r₂ (ρ 2 (rU x))) = r₀ x
    rw [← hres, ← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (h₀ : C(↥U₁, ↥U₀)).comp (h₀.symm : C(↥U₀, ↥U₁)) = ContinuousMap.id _ from
        ContinuousMap.ext h₀.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  have hsurj : primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀) ≤
      (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU)).map res := fun y hy => by
    obtain ⟨z, hz, hze⟩ := exists_map_subsetInclusion_eq hN hgUN hU₁ hV₁ hUV eU (k := 2)
      ((e₀ 2 ⟨y, hy⟩).2)
    obtain ⟨⟨z', hz'⟩, hzz⟩ := (eW 2).surjective ⟨z, hz⟩
    obtain rfl : ρ 2 z' = z := congrArg Subtype.val hzz
    refine ⟨z', hz', ?_⟩
    show singularCohomologyB.map ℚ ℚ 2 (h₀.symm : C(↥U₀, ↥U₁)) (r₂ (ρ 2 z')) = y
    rw [show r₂ (ρ 2 z') = (e₀ 2 ⟨y, hy⟩).1 from hze]
    show singularCohomologyB.map ℚ ℚ 2 (h₀.symm : C(↥U₀, ↥U₁))
      (singularCohomologyB.map ℚ ℚ 2 (h₀ : C(↥U₁, ↥U₀)) y) = y
    rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp,
      show (h₀ : C(↥U₁, ↥U₀)).comp (h₀.symm : C(↥U₀, ↥U₁)) = ContinuousMap.id _ from
        ContinuousMap.ext h₀.apply_symm_apply, singularCohomologyB.map_id, LinearMap.id_apply]
  have : FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) :=
    Submodule.finiteDimensional_of_le hsurj
  have hAU : A.map rU ≤ primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU) :=
    Submodule.map_le_iff_le_comap.2 fun x hx =>
      apply_mem_primitivePart rU (map_map_comm hgUval 2) hx.2
  have hC : finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 g₀)) +
      finrank ℚ (A.map rU) ≤
        finrank ℚ (A.map r₀) + finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 2 gU)) := by
    have h1 := Submodule.finrank_mono hsurj
    have h2 := finrank_map_add_le_of_le res hAU
    rw [← Submodule.map_comp, show res.comp rU = r₀ from LinearMap.ext hres₀] at h2
    omega
  obtain ⟨δ, hδ⟩ := exists_mayerVietorisConnecting hU₁ hV₁ hUV 1
  have hfdk : FiniteDimensional ℚ
      ↥(primitivePart N (singularCohomologyB.map ℚ ℚ 2 gW) ⊓ LinearMap.ker r₂) := by
    refine Submodule.finiteDimensional_of_le (S₂ :=
      (primitivePart N (singularCohomologyB.map ℚ ℚ 1 fI)).map δ) fun y hy => ?_
    obtain ⟨c, hc⟩ := IsMayerVietorisLift.exists_right (U := U₁) (V := V₁) y hy.2
      (Subsingleton.elim _ _)
    rw [← primitivePart_inf_range hN (map_pow_eq_one hfIN 1) δ fun b =>
      (hδ _ _).1 (((hδ b _).2 rfl).map gW f₁ fV fI (ContinuousMap.ext eU) (ContinuousMap.ext eV)
        (ContinuousMap.ext fun z => Subtype.ext ((eU _).trans (eI z).symm))
        (ContinuousMap.ext fun z => Subtype.ext ((eV _).trans (eI z).symm)))]
    exact ⟨hy.1, c, (hδ _ _).1 hc⟩
  have hker : finrank ℚ ↥(A ⊓ LinearMap.ker r₀) ≤
      finrank ℚ ↥(A ⊓ LinearMap.ker rU) +
        finrank ℚ ↥(primitivePart N (singularCohomologyB.map ℚ ℚ 2 gW) ⊓ LinearMap.ker r₂) := by
    rw [← finrank_map_add_finrank_inf_ker (ρ 2 ∘ₗ rU) (A ⊓ LinearMap.ker r₀), add_comm]
    refine add_le_add (Submodule.finrank_mono fun x hx => ⟨hx.1.1, ?_⟩)
      (Submodule.finrank_mono ?_)
    · exact (hbij 2).1 (hx.2.trans (map_zero _).symm)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨apply_mem_primitivePart (ρ 2) (hρ 2)
        (apply_mem_primitivePart rU (map_map_comm hgUval 2) hx.1.2), ?_⟩
      show r₂ (ρ 2 (rU x)) = 0
      rw [← hres, show r₀ x = 0 from hx.2, map_zero]
  have hMV := finrank_primitive_one_add_le hN hgUN hfIN hU₁ hV₁ hUV eU eV eI
  have h3 := finrank_primitive_three_eq hN hgUN hU₁ hV₁ hUV eU
  rw [(eW 1).finrank_eq, (eW 3).finrank_eq] at hdef
  rw [← (eI' 1).finrank_eq, ← (e₀ 1).finrank_eq] at hMV
  rw [← (e₀ 3).finrank_eq] at h3
  refine exists_isotropic_primitive hp hN hG (hiter hg₀g) hGp hGd hO g hgO hgN hg₀g hU hgU hU₀
    hU₀U hE₀ h4 ?_
  change finrank ℚ ↥(A ⊓ LinearMap.ker r₀) + _ + _ ≤
    _ + _ + finrank ℚ (A.map r₀) + finrank ℚ ↥(A ⊓ LinearMap.ker rU)
  change _ + finrank ℚ ↥(primitivePart N (singularCohomologyB.map ℚ ℚ 2 gW) ⊓
    LinearMap.ker r₂) ≤ _ at hMV
  change _ ≤ _ + finrank ℚ (A.map rU) + η at hdef
  omega

include hp hN in
/-- **The signature bound.**  See the module docstring. -/
theorem natAbs_signatureOn_primitive_le_of_end (hO : IsOrientation O) (g : X ≃ₜ X)
    (hgO : MapsOrientation (g.symm : C(X, X)) O O) (hgN : ∀ x, (g : X → X)^[N] x = x)
    (hG : ∀ e, (G : E → E)^[N] e = e) (hGp : ∀ e, p (G e) = g₀ (p e))
    (hGd : ∀ e, G ((1 : ℤ) +ᵥ e) = (1 : ℤ) +ᵥ G e) (hg₀g : ∀ y, (g₀ y : X) = g y)
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 1)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 2)]
    [FiniteDimensional ℚ (singularCohomologyB ℚ E ℚ 3)]
    (hE₀ : primitivePart N (singularCohomologyB.map ℚ ℚ 0 G) = ⊥)
    {U B : Set X} (hU : IsOpen U) (hgU : g ⁻¹' U = U) (hU₀ : IsOpen U₀) (hB : IsOpen B)
    (hsub : U₀ ∪ B ⊆ U)
    (hbij : ∀ k, Function.Bijective (singularCohomologyB.map ℚ ℚ k (inclusionMap hsub)))
    (hend : HasAcyclicEnd g N U)
    {gU : C(↥U, ↥U)} (hgUval : ∀ y, (gU y : X) = g y)
    (hU0 : primitivePart N (singularCohomologyB.map ℚ ℚ 0 gU) = ⊥)
    {gB : C(↥B, ↥B)} (hgB : ∀ y, (gB y : X) = g y)
    [Subsingleton (singularCohomologyB ℚ ↥B ℚ 1)] [Subsingleton (singularCohomologyB ℚ ↥B ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ ↥B ℚ 3)]
    {gI : C(↥(U₀ ∩ B), ↥(U₀ ∩ B))} (hgI : ∀ y, (gI y : X) = g y)
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 0 gI))]
    [FiniteDimensional ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gI))]
    (hI₁ : finrank ℚ (primitivePart N (singularCohomologyB.map ℚ ℚ 1 gI)) ≤ N.totient)
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 2)]
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 3)]
    [Subsingleton (singularCohomologyB ℚ ↥(U₀ ∩ B) ℚ 4)] :
    ((Oriented.selfPairing hO (show 2 + 2 = 4 from rfl)).signatureOn
      (classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))))).natAbs ≤
        N.totient := by
  obtain ⟨I, hIA, -, hI, hR, -, hm⟩ := exists_isotropic_of_end hp hN hO g hgO hgN hG hGp hGd hg₀g
    hE₀ hU hgU hU₀ hB hsub hbij hend.hasPrimitiveEnd hgUval hU0 hgB hgI hI₁
  have hres' : ∀ x ∈ classesIn U 2 ⊓
      primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))),
      singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U) x = 0 → x = 0 :=
    fun x hx h => eq_zero_of_map_subsetInclusion hN hgN hgUval hend hU hx.1 hx.2 h
  have : FiniteDimensional ℚ (singularCohomologyB ℚ X ℚ 2) :=
    Oriented.finiteDimensional_middle hO (by decide) rfl
  have hR0 : classesIn U 2 ⊓ primitivePart N (singularCohomologyB.map ℚ ℚ 2 (g : C(X, X))) ⊓
      LinearMap.ker (singularCohomologyB.map ℚ ℚ 2 (subsetInclusion U)) = ⊥ :=
    (Submodule.eq_bot_iff _).2 fun x hx => hres' x hx.1 hx.2
  rw [hR0, finrank_bot, add_zero, add_zero] at hm
  exact natAbs_signatureOn_le_of_isotropic _ (Oriented.selfPairing_isSymm hO rfl (by decide))
    (fun x hx h => hres' x hx (map_subsetInclusion_eq_zero_of_orthogonal hO g hgO hN hgN hU hgU
      hx.2 h)) hIA (fun x hx => hI hx x hx) hm

end CassonGordon
