import Canon.Bridge.Proofs.Topology.GraphCoverEuler
import Canon.Other.Proofs.Lemmas.Manifold.RetractCover

/-!
# The Euler characteristic of finite coverings

A finite covering of a contractible space deforms onto a fibre, so over a space covered along a
graph by contractible pieces and gates a `k`-sheeted covering has `k` times the Euler
characteristic. A covering of a deformation retract is homotopy equivalent to its pullback when
the deformation moves each point within a fibre of the retraction.

## Main results

* `Canon.IsCoveringMap.hasEulerChar_of_contractible`
* `Canon.IsCoveringMap.hasEulerChar_of_graphCover`
* `Canon.RetractCover.hasEulerChar_of_pullback`
* `Canon.RetractCover.isCoveringMap_fst`
-/

noncomputable section

open Set Topology
open scoped unitInterval

namespace Canon

/-- The Euler characteristic of a finite discrete space is its number of points. -/
theorem hasEulerChar_of_discrete (F : Type) [TopologicalSpace F] [DiscreteTopology F] [Finite F] :
    HasEulerChar F (Nat.card F) := by
  classical
  let : Fintype F := Fintype.ofFinite F
  have h := HasEulerChar.biUnion_finset (Finset.univ : Finset F) (A := fun a => {a})
    (χ := fun _ => 1) (fun _ _ => isOpen_discrete _)
    (fun a _ b _ hab => disjoint_singleton.2 hab) fun a _ => by
      have : ContractibleSpace ({a} : Set F) :=
        (Homeomorph.homeomorphOfUnique ({a} : Set F) Unit).contractibleSpace
      exact hasEulerChar_of_contractible
  have hu : (⋃ a ∈ (Finset.univ : Finset F), ({a} : Set F)) = univ := by simp [iUnion_of_singleton]
  rw [hu] at h
  simpa [Nat.card_eq_fintype_card] using h.of_homeomorph (Homeomorph.Set.univ F)

variable {E P : Type} [TopologicalSpace E] [TopologicalSpace P] {p : E → P} {k : ℕ}

/-- A finite covering of a contractible space has as Euler characteristic its number of sheets. -/
theorem IsCoveringMap.hasEulerChar_of_contractible (hp : IsCoveringMap p) [ContractibleSpace P]
    (hk : ∀ x, Nat.card (p ⁻¹' {x}) = k) (hk0 : k ≠ 0) : HasEulerChar E k := by
  obtain ⟨x₀, ⟨H⟩⟩ := id_nullhomotopic P
  let H' : C(I × E, P) := ⟨fun a => H (a.1, p a.2), by
    have := hp.continuous
    fun_prop⟩
  have hH0 : ∀ e, H' (0, e) = p e := fun e => H.apply_zero _
  let L := hp.liftHomotopy H' (ContinuousMap.id E) hH0
  have hL : ∀ a, p (L a) = H' a := congrFun (hp.liftHomotopy_lifts H' _ hH0)
  have hL0 : ∀ e, L (0, e) = e := hp.liftHomotopy_zero H' _ hH0
  have : DiscreteTopology (p ⁻¹' {x₀}) := (hp x₀).1
  have : Finite (p ⁻¹' {x₀}) := Nat.finite_of_card_ne_zero (by rw [hk]; exact hk0)
  let r : C(E, (p ⁻¹' {x₀} : Set E)) :=
    ⟨fun e => ⟨L (1, e), (hL _).trans (H.apply_one _)⟩, by fun_prop⟩
  -- maps to the fibre that are homotopic are equal
  have hconst : ∀ e t, r (L (t, e)) = r e := fun e t =>
    (PreconnectedSpace.constant inferInstance
      (f := fun s : I => r (L (s, e))) (by fun_prop) (x := t) (y := 0)).trans
      (congrArg r (hL0 e))
  have hsurj : Function.Surjective r := by
    intro y
    let γ : C(I, P) := ⟨fun t => H (unitInterval.symm t, x₀), by fun_prop⟩
    have hγ0 : γ 0 = p y.1 := by
      show H (unitInterval.symm 0, x₀) = p y.1
      rw [unitInterval.symm_zero, H.apply_one]
      exact y.2.symm
    let Γ := hp.liftPath γ y.1 hγ0
    have hΓ : ∀ t, p (Γ t) = γ t := congrFun (hp.liftPath_lifts γ y.1 hγ0)
    have hx : p (Γ 1) = x₀ := by
      rw [hΓ]
      show H (unitInterval.symm 1, x₀) = x₀
      rw [unitInterval.symm_one, H.apply_zero]
      rfl
    have heq : (fun t => L (t, Γ 1)) = fun t => Γ (unitInterval.symm t) :=
      hp.eq_of_comp_eq (by fun_prop) (by fun_prop) (funext fun t => by
        show p (L (t, Γ 1)) = p (Γ (unitInterval.symm t))
        rw [hL, hΓ]
        show H (t, p (Γ 1)) = H (unitInterval.symm (unitInterval.symm t), x₀)
        rw [hx, unitInterval.symm_symm]) 0 (by rw [hL0, unitInterval.symm_zero])
    refine ⟨Γ 1, Subtype.ext ?_⟩
    show L (1, Γ 1) = y.1
    rw [congrFun heq 1, unitInterval.symm_one]
    exact hp.liftPath_zero γ y.1 hγ0
  have h := hasEulerChar_of_discrete (p ⁻¹' {x₀})
  rw [hk] at h
  refine h.of_homotopyEquiv (ContinuousMap.HomotopyEquiv.symm
    { toFun := r
      invFun := ⟨Subtype.val, continuous_subtype_val⟩
      left_inv := ContinuousMap.Homotopic.symm ⟨⟨L, hL0, fun e => rfl⟩⟩
      right_inv := ?_ })
  convert ContinuousMap.Homotopic.refl (ContinuousMap.id (p ⁻¹' {x₀} : Set E)) using 1
  ext y
  obtain ⟨e, rfl⟩ := hsurj y
  exact congrArg Subtype.val (hconst e 1)

/-- Over a space covered along a graph by contractible pieces and gates a covering with `k`
sheets has `k` times the number of vertices less the number of edges. -/
theorem IsCoveringMap.hasEulerChar_of_graphCover (hp : IsCoveringMap p)
    (hk : ∀ x, Nat.card (p ⁻¹' {x}) = k) (hk0 : k ≠ 0) {V G : Type*} [Fintype V] [Fintype G]
    {piece : V → Set P} {gate : G → Set P} {src tgt : G → V}
    (hopen : ∀ v, IsOpen (piece v)) (hgopen : ∀ e, IsOpen (gate e))
    (hpiece : ∀ v, ContractibleSpace (piece v)) (hgate : ∀ e, ContractibleSpace (gate e))
    (hcov : ∀ x, ∃ v, x ∈ piece v) (hloop : ∀ e, src e ≠ tgt e)
    (hsub : ∀ e, gate e ⊆ piece (src e) ∩ piece (tgt e))
    (hdisj : Pairwise fun e e' => Disjoint (gate e) (gate e'))
    (hmeet : ∀ i j x, i ≠ j → x ∈ piece i → x ∈ piece j →
      ∃ e, x ∈ gate e ∧ (src e = i ∧ tgt e = j ∨ src e = j ∧ tgt e = i)) :
    HasEulerChar E (k * ((Fintype.card V : ℤ) - Fintype.card G)) := by
  have key : ∀ A : Set P, ContractibleSpace A → HasEulerChar (p ⁻¹' A) k := fun A hA => by
    refine IsCoveringMap.hasEulerChar_of_contractible (hp.restrictPreimage A) (fun x => ?_) hk0
    rw [← hk x.1]
    exact Nat.card_congr
      { toFun := fun e => ⟨e.1.1, congrArg Subtype.val e.2⟩
        invFun := fun e => ⟨⟨e.1, show p e.1 ∈ A from mem_of_eq_of_mem e.2 x.2⟩,
          Subtype.ext e.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  exact HasEulerChar.of_graphCover (fun v => (hopen v).preimage hp.continuous)
    (fun e => (hgopen e).preimage hp.continuous) (fun v => key _ (hpiece v))
    (fun e => key _ (hgate e)) (fun e => hcov (p e)) hloop (fun e => preimage_mono (hsub e))
    (fun e e' h => (hdisj h).preimage p) fun i j x => hmeet i j (p x)

namespace RetractCover

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {q : E → A} {r : C(B, A)}

/-- The pullback of a compact covering is a covering. -/
theorem isCoveringMap_fst [CompactSpace E] [T2Space E] [T2Space A] [T2Space B]
    (hq : IsCoveringMap q) (hfin : ∀ a, (q ⁻¹' {a}).Finite) :
    IsCoveringMap fun y : Pullback r q => y.1.1 := by
  rw [isCoveringMap_iff_isCoveringMapOn_univ]
  refine IsClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn ?_ (fun b _ => ?_) ?_
  · exact isClosedMap_fst_of_compactSpace.comp
      (isClosed_eq (r.continuous.comp continuous_fst)
        (hq.continuous.comp continuous_snd)).isClosedEmbedding_subtypeVal.isClosedMap
  · refine Finite.of_injOn (f := fun y : Pullback r q => y.1.2)
      (t := q ⁻¹' {r b}) (fun y hy => y.2.symm.trans (congrArg r hy)) ?_ (hfin _)
    exact fun y hy z hz h =>
      Subtype.ext (Prod.ext ((hy : y.1.1 = b).trans (hz : z.1.1 = b).symm) h)
  · rw [preimage_univ, ← isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact isLocalHomeomorph_fst hq

omit [TopologicalSpace E] in
/-- The fibres of the pullback are those of the covering. -/
theorem natCard_fiber (b : B) :
    Nat.card ((fun y : Pullback r q => y.1.1) ⁻¹' {b}) = Nat.card (q ⁻¹' {r b}) :=
  Nat.card_congr
    { toFun := fun y => ⟨y.1.1.2, y.1.2.symm.trans (congrArg r y.2)⟩
      invFun := fun e => ⟨⟨(b, e.1), (show q e.1 = r b from e.2).symm⟩, rfl⟩
      left_inv := fun y => Subtype.ext (Subtype.ext (Prod.ext (Eq.symm y.2) rfl))
      right_inv := fun _ => rfl }

/-- A covering of a deformation retract has the Euler characteristic of its pullback, if the
deformation keeps the retraction. -/
theorem hasEulerChar_of_pullback (hq : Continuous q) (ι : C(A, B)) (H : C(I × B, B))
    (hr : ∀ a, r (ι a) = a) (h0 : ∀ b, H (0, b) = b) (h1 : ∀ b, H (1, b) = ι (r b))
    (hrH : ∀ t b, r (H (t, b)) = r b) {χ : ℤ} (h : HasEulerChar (Pullback r q) χ) :
    HasEulerChar E χ := by
  let g : C(E, Pullback r q) := ⟨fun e => ⟨(ι (q e), e), hr _⟩, by fun_prop⟩
  let f : C(Pullback r q, E) := ⟨fun y => y.1.2, by fun_prop⟩
  let G : C(I × Pullback r q, Pullback r q) :=
    ⟨fun a => ⟨(H (a.1, a.2.1.1), a.2.1.2), (hrH _ _).trans a.2.2⟩, by fun_prop⟩
  have hG : (g.comp f).Homotopic (ContinuousMap.id _) :=
    ContinuousMap.Homotopic.symm ⟨⟨G, fun y => Subtype.ext (Prod.ext (h0 _) rfl),
      fun y => Subtype.ext (Prod.ext ((h1 _).trans (congrArg ι y.2)) rfl)⟩⟩
  exact h.of_homotopyEquiv
    { toFun := f
      invFun := g
      left_inv := hG
      right_inv := ContinuousMap.Homotopic.refl _ }

end RetractCover

end Canon

end
