/-
The deck transformation of an infinite cyclic covering is homotopic to the identity over a set
that carries a circle action whose orbits have monodromy a generator.
-/
import Canon.Lemmas.CyclicCover.GermInduction
import Canon.Lemmas.SingularHomology.Basic
import Mathlib.Topology.Homotopy.Lifting

/-!
# Rotation about a set and the deck transformation

Let `p : E → Y` be a quotient covering map for an action of the integers on `E`, and let `W` be
a set of the base with a homotopy `F` from the identity of `W` to itself such that the loop
`t ↦ F (t, w)` through each point `w` of `W` lifts to paths from `a` to `1 +ᵥ a` or to
`-1 +ᵥ a`.  Then the lift of `F` to the part of `E` over `W` is a homotopy from the identity to
the deck transformation or to its inverse, on each of two open and closed parts, so that the deck
transformation `y ↦ 1 +ᵥ y` is homotopic to the identity there and acts trivially on homology
(`CyclicCovering.homologyShift_eq_self_of_lift`).

This applies to the complement `Zᶜ` of a set `Z` of a space `M` near a point with a chart
`Φ` to a space `V` in which `Z` becomes a set `P` and which carries a "rotation about `P`": a
homotopy `ρ` of `V` that starts at the identity and preserves the complement of `P`.  If the
neighbourhoods of the compact subsets of `P` that are invariant under `ρ` are cofinal, and the
rotation loops of the chart have monodromy a generator of the deck group, then `t - 1` is
nilpotent of order one near every compact subset of `Z` in the chart
(`CyclicCovering.isShiftNilpotentNear_one_of_rotation`).
-/

open CategoryTheory AlgebraicTopology SingularHomology unitInterval

namespace CyclicCovering

variable {E Y : Type} [TopologicalSpace E] [TopologicalSpace Y] [AddAction ℤ E] {p : E → Y}

/-- **The deck transformation is homotopic to the identity over a set with a rotation.**  Let
`F` be a homotopy of a set `W` of the base into itself that starts at the identity, such that
every lift starting at `a` of the path `t ↦ F (t, p a)` ends at `1 +ᵥ a` or at `-1 +ᵥ a`.  Then
the deck transformation `y ↦ 1 +ᵥ y` induces the identity on the homology of the preimage of
`W`.

The lift `G` of `F` to the preimage of `W` starts at the identity and ends at a map which sends
each point `a` to `1 +ᵥ a` or to `-1 +ᵥ a`; the set of the points of the first kind is open and
closed, being an equaliser of two lifts of one map.  On it `G` is a homotopy from the identity
to the deck transformation; on its complement the deck transformation applied to `G` run
backwards is one. -/
theorem homologyShift_eq_self_of_lift (hp : IsAddQuotientCoveringMap p ℤ) {W : Set Y}
    (F : C(I × ↥W, ↥W)) (hF0 : ∀ w, F (0, w) = w)
    (hmono : ∀ (a : E) (ha : p a ∈ W) (γ : C(I, E)), γ 0 = a →
      (∀ t, p (γ t) = F (t, ⟨p a, ha⟩)) → γ 1 = (1 : ℤ) +ᵥ a ∨ γ 1 = (-1 : ℤ) +ᵥ a)
    (k : ℕ) (x : preimageHomology p W k) : homologyShift hp W k x = x := by
  classical
  have cov := hp.isCoveringMap
  -- the homotopy read on the preimage of `W`, and its lift
  let Hbase : C(I × ↥(p ⁻¹' W), Y) :=
    ⟨fun ta => (F (ta.1, ⟨p ta.2, ta.2.2⟩) : Y), continuous_subtype_val.comp (F.continuous.comp
      (continuous_fst.prodMk ((cov.continuous.comp
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))⟩
  let f : C(↥(p ⁻¹' W), E) := ⟨Subtype.val, continuous_subtype_val⟩
  have H_0 : ∀ a, Hbase (0, a) = p (f a) := fun a => congrArg Subtype.val (hF0 _)
  let G : C(I × ↥(p ⁻¹' W), E) := cov.liftHomotopy Hbase f H_0
  have hl : ∀ t a, p (G (t, a)) = Hbase (t, a) := fun t a =>
    congrFun (cov.liftHomotopy_lifts Hbase f H_0) (t, a)
  have hl0 : ∀ a : ↥(p ⁻¹' W), G (0, a) = a := cov.liftHomotopy_zero Hbase f H_0
  have hmem : ∀ ta, G ta ∈ p ⁻¹' W := fun ta => by
    rw [Set.mem_preimage, hl ta.1 ta.2]
    exact (F _).2
  have h1 : ∀ a : ↥(p ⁻¹' W), G (1, a) = (1 : ℤ) +ᵥ (a : E) ∨ G (1, a) = (-1 : ℤ) +ᵥ (a : E) :=
    fun a => hmono a a.2 ⟨fun t => G (t, a), G.continuous.comp (Continuous.prodMk_left a)⟩
      (hl0 a) (fun t => hl t a)
  -- the points at which the lift ends at `1 +ᵥ a` form an open and closed set
  have c₁ : Continuous fun a : ↥(p ⁻¹' W) => G (1, a) :=
    G.continuous.comp (Continuous.prodMk_right 1)
  have c₂ : ∀ j : ℤ, Continuous fun a : ↥(p ⁻¹' W) => j +ᵥ (a : E) := fun j =>
    (hp.continuous_const_vadd j).comp continuous_subtype_val
  have hpg : ∀ j : ℤ, (j = 1 ∨ j = -1) →
      (p ∘ fun a : ↥(p ⁻¹' W) => G (1, a)) = p ∘ fun a : ↥(p ⁻¹' W) => j +ᵥ (a : E) := by
    intro j _
    funext a
    rcases h1 a with h | h
    · simp only [Function.comp_apply, h, hp.map_vadd]
    · simp only [Function.comp_apply, h, hp.map_vadd]
  have inj := cov.isLocalHomeomorph.isLocallyInjective
  have oP : IsOpen {a : ↥(p ⁻¹' W) | G (1, a) = (1 : ℤ) +ᵥ (a : E)} :=
    inj.isOpen_eqLocus c₁ (c₂ 1) (hpg 1 (Or.inl rfl))
  have oM : IsOpen {a : ↥(p ⁻¹' W) | G (1, a) = (-1 : ℤ) +ᵥ (a : E)} :=
    inj.isOpen_eqLocus c₁ (c₂ (-1)) (hpg (-1) (Or.inr rfl))
  have hne : ∀ a : E, (1 : ℤ) +ᵥ a ≠ (-1 : ℤ) +ᵥ a := fun a h => by
    have := hp.isCancelVAdd
    have h2 : (1 : ℤ) = -1 := IsCancelVAdd.right_cancel _ _ _ h
    omega
  have hcompl : {a : ↥(p ⁻¹' W) | G (1, a) = (1 : ℤ) +ᵥ (a : E)}ᶜ =
      {a : ↥(p ⁻¹' W) | G (1, a) = (-1 : ℤ) +ᵥ (a : E)} := by
    ext a
    exact ⟨fun h => (h1 a).resolve_left h, fun h h' => hne _ (h'.symm.trans h)⟩
  have hcl : IsClopen {a : ↥(p ⁻¹' W) | G (1, a) = (1 : ℤ) +ᵥ (a : E)} :=
    ⟨isOpen_compl_iff.1 (hcompl ▸ oM), oP⟩
  set S : Set (I × ↥(p ⁻¹' W)) :=
    Prod.snd ⁻¹' {a : ↥(p ⁻¹' W) | G (1, a) = (1 : ℤ) +ᵥ (a : E)} with hS
  have hScl : IsClopen S := hcl.preimage continuous_snd
  -- the homotopy from the identity to the deck transformation
  let G₁ : I × ↥(p ⁻¹' W) → ↥(p ⁻¹' W) := fun ta => ⟨G ta, hmem ta⟩
  let G₂ : I × ↥(p ⁻¹' W) → ↥(p ⁻¹' W) := fun ta =>
    ⟨(1 : ℤ) +ᵥ G (σ ta.1, ta.2), vadd_mem_preimage hp W 1 (hmem (σ ta.1, ta.2))⟩
  have cG₁ : Continuous G₁ := G.continuous.subtype_mk _
  have cG₂ : Continuous G₂ := ((hp.continuous_const_vadd 1).comp (G.continuous.comp
    ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))).subtype_mk _
  have cG' : Continuous (S.piecewise G₁ G₂) :=
    Continuous.piecewise (fun a ha => by rw [hScl.frontier_eq] at ha; exact ha.elim) cG₁ cG₂
  let Gh : ContinuousMap.Homotopy (ContinuousMap.id ↥(p ⁻¹' W)) (preimageShift hp W) :=
    { toFun := S.piecewise G₁ G₂
      continuous_toFun := cG'
      map_zero_left := fun a => by
        by_cases ha : ((0 : I), a) ∈ S
        · rw [Set.piecewise_eq_of_mem _ _ _ ha]
          exact Subtype.ext (hl0 a)
        · rw [Set.piecewise_eq_of_notMem _ _ _ ha]
          have ha' : G (1, a) = (-1 : ℤ) +ᵥ (a : E) := (h1 a).resolve_left ha
          refine Subtype.ext ?_
          show (1 : ℤ) +ᵥ G (σ 0, a) = a
          rw [unitInterval.symm_zero, ha', ← add_vadd]
          simp
      map_one_left := fun a => by
        by_cases ha : ((1 : I), a) ∈ S
        · rw [Set.piecewise_eq_of_mem _ _ _ ha]
          exact Subtype.ext ha
        · rw [Set.piecewise_eq_of_notMem _ _ _ ha]
          refine Subtype.ext ?_
          show (1 : ℤ) +ᵥ G (σ 1, a) = (1 : ℤ) +ᵥ (a : E)
          rw [unitInterval.symm_one, hl0] }
  have hhom : (TopCat.ofHom (ContinuousMap.id ↥(p ⁻¹' W))).hom.Homotopic
      (TopCat.ofHom (preimageShift hp W)).hom := ⟨Gh⟩
  have hmap := singularHomologyFunctor_map_eq_of_homotopic (ModuleCat.of ℤ ℤ) k hhom
  have hx := congrArg (fun φ => φ.hom x) hmap
  have hid : TopCat.ofHom (ContinuousMap.id ↥(p ⁻¹' W)) = 𝟙 (TopCat.of ↥(p ⁻¹' W)) := rfl
  simp only [hid, CategoryTheory.Functor.map_id, ModuleCat.hom_id, LinearMap.id_apply] at hx
  exact hx.symm

section Chart

variable {M : Type} [TopologicalSpace M] {Z : Set M} {p : E → ↥Zᶜ} {V : Type*}
  [TopologicalSpace V]

/-- **Nilpotency of order one of `t - 1` near a compact set in a chart with a rotation.**  Let
`Z` be a set of a space `M`, let `p : E → Zᶜ` be a quotient covering map by the integers, and
let `Φ` be a chart of `M` with values in a space `V` that carries `Z` to a set `P`.  Let `ρ` be
a homotopy of `V` that starts at the identity and preserves the complement of `P` (a rotation
about `P`), and let `T` be an open set of `V` such that

* every neighbourhood of a compact subset of `P ∩ T` contains an open neighbourhood that is
  invariant under `ρ`, and
* for every point `a` of `E` over a point of the chart whose image lies in `T`, every lift
  starting at `a` of the rotation loop `t ↦ Φ⁻¹ (ρ (t, Φ (p a)))` ends at `1 +ᵥ a` or at
  `-1 +ᵥ a`.

Then `t - 1` is nilpotent of order one near every compact subset `L` of `Z` that lies in the
domain of the chart and is carried into `T`: every open neighbourhood `N` of `L` contains an
open neighbourhood `N'` of `L` such that the deck transformation induces the identity on the
homology of the part of `E` over `N' \ Z`. -/
theorem isShiftNilpotentNear_one_of_rotation (hp : IsAddQuotientCoveringMap p ℤ)
    (Φ : OpenPartialHomeomorph M V) (P : Set V) (hΦ : ∀ x ∈ Φ.source, x ∈ Z ↔ Φ x ∈ P)
    (ρ : C(I × V, V)) (hρ0 : ∀ v, ρ (0, v) = v) (hρP : ∀ t v, v ∉ P → ρ (t, v) ∉ P)
    {T : Set V} (hT : IsOpen T)
    (hcof : ∀ C : Set V, IsCompact C → C ⊆ P → C ⊆ T → ∀ G : Set V, IsOpen G → C ⊆ G →
      ∃ G' : Set V, IsOpen G' ∧ C ⊆ G' ∧ G' ⊆ G ∧ ∀ t v, v ∈ G' → ρ (t, v) ∈ G')
    (hmono : ∀ a : E, ((p a : ↥Zᶜ) : M) ∈ Φ.source → Φ (p a) ∈ T → ∀ γ : C(I, E), γ 0 = a →
      (∀ t, ((p (γ t) : ↥Zᶜ) : M) = Φ.symm (ρ (t, Φ (p a)))) →
        γ 1 = (1 : ℤ) +ᵥ a ∨ γ 1 = (-1 : ℤ) +ᵥ a)
    {L : Set M} (hL : IsCompact L) (hLZ : L ⊆ Z) (hLs : L ⊆ Φ.source) (hLT : Φ '' L ⊆ T) :
    IsShiftNilpotentNear hp (Subtype.val : ↥Zᶜ → M) L 1 := by
  intro N hN hLN
  -- an invariant neighbourhood of the image of `L` inside the image of `N`
  have hGo : IsOpen (T ∩ (Φ.target ∩ Φ.symm ⁻¹' N)) :=
    hT.inter (Φ.isOpen_inter_preimage_symm hN)
  have hC : IsCompact (Φ '' L) := hL.image_of_continuousOn (Φ.continuousOn.mono hLs)
  have hCP : Φ '' L ⊆ P := by
    rintro _ ⟨x, hx, rfl⟩
    exact (hΦ x (hLs hx)).1 (hLZ hx)
  have hCG : Φ '' L ⊆ T ∩ (Φ.target ∩ Φ.symm ⁻¹' N) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hLT ⟨x, hx, rfl⟩, Φ.map_source (hLs hx), ?_⟩
    rw [Set.mem_preimage, Φ.left_inv (hLs hx)]
    exact hLN hx
  obtain ⟨G', hG'o, hCG', hG'G, hinv⟩ := hcof _ hC hCP hLT _ hGo hCG
  have hN'N : Φ.source ∩ Φ ⁻¹' G' ⊆ N := fun x hx => by
    have h := (hG'G hx.2).2.2
    rwa [Set.mem_preimage, Φ.left_inv hx.1] at h
  refine ⟨Φ.source ∩ Φ ⁻¹' G', Φ.isOpen_inter_preimage hG'o,
    fun x hx => ⟨hLs hx, hCG' ⟨x, hx, rfl⟩⟩, hN'N, fun k x => ?_⟩
  -- the rotation on the part of the chart over the invariant neighbourhood
  have hv : ∀ (t : I) (m : M), m ∈ Φ.source ∩ Φ ⁻¹' G' → ρ (t, Φ m) ∈ G' := fun t m hm =>
    hinv t _ hm.2
  have hvt : ∀ (t : I) (m : M), m ∈ Φ.source ∩ Φ ⁻¹' G' → ρ (t, Φ m) ∈ Φ.target := fun t m hm =>
    (hG'G (hv t m hm)).2.1
  have hZ : ∀ (t : I) (m : M), m ∈ Φ.source ∩ Φ ⁻¹' G' → m ∉ Z → Φ.symm (ρ (t, Φ m)) ∈ Zᶜ :=
    fun t m hm hmZ h => by
      have h2 := (hΦ _ (Φ.map_target (hvt t m hm))).1 h
      rw [Φ.right_inv (hvt t m hm)] at h2
      exact hρP t _ (fun h3 => hmZ ((hΦ m hm.1).2 h3)) h2
  have hN' : ∀ (t : I) (m : M), m ∈ Φ.source ∩ Φ ⁻¹' G' →
      Φ.symm (ρ (t, Φ m)) ∈ Φ.source ∩ Φ ⁻¹' G' := fun t m hm => by
    refine ⟨Φ.map_target (hvt t m hm), ?_⟩
    rw [Set.mem_preimage, Φ.right_inv (hvt t m hm)]
    exact hv t m hm
  let W : Set ↥Zᶜ := Subtype.val ⁻¹' (Φ.source ∩ Φ ⁻¹' G')
  have cΦ : Continuous fun tw : I × ↥W => Φ ((tw.2 : ↥Zᶜ) : M) :=
    Φ.continuousOn.comp_continuous
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))
      fun tw => tw.2.2.1
  have cρ : Continuous fun tw : I × ↥W => ρ (tw.1, Φ ((tw.2 : ↥Zᶜ) : M)) :=
    ρ.continuous.comp (continuous_fst.prodMk cΦ)
  have cF : Continuous fun tw : I × ↥W => Φ.symm (ρ (tw.1, Φ ((tw.2 : ↥Zᶜ) : M))) :=
    Φ.continuousOn_symm.comp_continuous cρ fun tw => hvt tw.1 _ tw.2.2
  let F : C(I × ↥W, ↥W) :=
    ⟨fun tw => ⟨⟨Φ.symm (ρ (tw.1, Φ ((tw.2 : ↥Zᶜ) : M))), hZ tw.1 _ tw.2.2 tw.2.1.2⟩,
      hN' tw.1 _ tw.2.2⟩, (cF.subtype_mk _).subtype_mk _⟩
  have hF0 : ∀ w, F (0, w) = w := fun w => by
    refine Subtype.ext (Subtype.ext ?_)
    show Φ.symm (ρ (0, Φ ((w : ↥Zᶜ) : M))) = ((w : ↥Zᶜ) : M)
    rw [hρ0, Φ.left_inv w.2.1]
  have hmono' : ∀ (a : E) (ha : p a ∈ W) (γ : C(I, E)), γ 0 = a →
      (∀ t, p (γ t) = F (t, ⟨p a, ha⟩)) → γ 1 = (1 : ℤ) +ᵥ a ∨ γ 1 = (-1 : ℤ) +ᵥ a :=
    fun a ha γ h0 hγ => hmono a ha.1 (hG'G ha.2).1 γ h0
      fun t => congrArg Subtype.val (hγ t)
  have hx := homologyShift_eq_self_of_lift hp F hF0 hmono' k x
  rw [Function.iterate_one, ← preimageHomologyMap_shiftSubOne, shiftSubOne_apply, hx, sub_self,
    map_zero]

end Chart

end CyclicCovering
