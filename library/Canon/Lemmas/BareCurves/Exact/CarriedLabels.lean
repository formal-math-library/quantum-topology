/-
Lemmas only: the labels of a bare map and of the maps near it.
-/
import Canon.Lemmas.BareCurves.Exact.NearLevel
import Canon.Lemmas.BareCurves.Exact.Setting
import Canon.Lemmas.BareCurves.NearValues

/-!
# Labels are carried along

Off finitely many points the labels of a branch tend to those of a nearby map.  If the labels are
locally constant over some open sets of the target, they do so at all points over compact subsets,
and labels with finitely many values do not change there.

## Main results

* `BareCurves.IsTamedFamily.eventually_exists_diffeomorph`: the labels are nearly the same.
* `BareCurves.IsTamedFamily.eventually_exists_diffeomorph_eq`: labels with finitely many values.
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type} [NormedAddCommGroup T]
  [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {N n : ℕ}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}
  [FiniteDimensional ℝ E] [T2Space X] [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {W : Fin N → Set X}
  (h : IsTamedFamily w σ J J₀ i) {a : Labels σ J (range i) n (Fin N → ℝ)}
  (hW : ∀ j, IsOpen (W j)) {C : Fin N → Set X} (hC : ∀ j, IsCompact (C j) ∧ C j ⊆ W j)
  {B : Set (Fin N)} {t : T} {u : BareMap (range i)}

include h hW hC

/-- **The labels of nearby maps** are nearly the same over compact sets, if they are locally
constant over neighbourhoods of these. -/
theorem IsTamedFamily.eventually_exists_diffeomorph
    (ha : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, a.label q.1 q.2 k p' j = a.label q.1 q.2 k p j) (k : Fin n)
    (P : Finset u.carrier) {𝓑 : Set (Σ v : BareMap (range i), u.carrier → v.carrier)}
    (h𝓑 : 𝓑 ∈ u.exactApproach P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in a.near t u k P, eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ x.1.2.1.carrier,
        (⟨x.1.2.1, θ⟩ : Σ v : BareMap (range i), u.carrier → v.carrier) ∈ 𝓑 ∧
          ∀ j ∈ B, ∀ p, x.1.2.1.toFun (θ p) ∈ C j → u.toFun p ∈ W j ∧
            |a.label x.1.1 x.1.2.1 x.2 (θ p) j - a.label t u k p j| ≤ ε := by
  classical
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have := u.neBot_punctured
  -- the values near those at a point
  let Y (p : u.carrier) : Set X := ⋂ j, if u.toFun p ∈ W j then W j else (C j)ᶜ
  have hY (p) : IsOpen (Y p) := isOpen_iInter_of_finite fun j => by
    split_ifs
    exacts [hW j, (hC j).1.isClosed.isOpen_compl]
  have hpY (p) : u.toFun p ∈ Y p := mem_iInter.2 fun j => by
    split_ifs with hp
    exacts [hp, fun hp' => hp ((hC j).2 hp')]
  -- discs, and points in them
  choose K hK hK' hKY using fun p => exists_mem_nhds_isClosed_subset
    (((hY p).preimage u.continuous_toFun).mem_nhds (hpY p))
  let D (p : u.carrier) := connectedComponentIn (interior (K p)) p
  have hD (p) : IsOpen (D p) := isOpen_interior.connectedComponentIn
  have hpD (p) : p ∈ D p := mem_connectedComponentIn (mem_interior_iff_mem_nhds.2 (hK p))
  have hDK (p) : D p ⊆ K p := (connectedComponentIn_subset _ _).trans interior_subset
  choose q hqD hqP using fun p =>
    (dense_univ.sdiff_finset P).inter_open_nonempty _ (hD p) ⟨p, hpD p⟩
  let O : Set u.carrier := (⋃ p ∈ P, D p) ∩ (q '' P)ᶜ
  have hO : IsOpen O := (isOpen_biUnion fun p _ => hD p).inter
    (P.finite_toSet.image q).isClosed.isOpen_compl
  have hPO : ↑P ⊆ O := fun p hp => ⟨mem_biUnion hp (hpD p), by
    rintro ⟨p', -, rfl⟩
    exact (hqP p').2 hp⟩
  -- the values of nearby maps
  let U : Set (u.carrier × X) := (⋂ j, {x | x.2 ∉ C j ∨ u.toFun x.1 ∈ W j}) ∩
    ⋂ p ∈ P, {x | x.1 ∉ K p ∨ x.2 ∈ Y p}
  have hU : IsOpen U := (isOpen_iInter_of_finite fun j =>
    ((hC j).1.isClosed.isOpen_compl.preimage continuous_snd).union
      ((hW j).preimage (u.continuous_toFun.comp continuous_fst))).inter
    (P.finite_toSet.isOpen_biInter fun p _ => ((hK' p).isOpen_compl.preimage continuous_fst).union
      ((hY p).preimage continuous_snd))
  have hU' (p) : (p, u.toFun p) ∈ U := ⟨mem_iInter.2 fun j => or_iff_not_imp_left.2 fun hj =>
    (hC j).2 (not_not.1 hj), mem_iInter₂.2 fun p' _ => or_iff_not_imp_left.2 fun hp =>
      hKY p' (not_not.1 hp)⟩
  have hJ : IsAlmostComplexStructure (J t) := by
    obtain ⟨O, hO, hJ, -⟩ := h.isSmoothFamily t
    exact hJ t (mem_of_mem_nhds hO)
  refine Labels.mem_near.2 ⟨O, hO, hPO, ε, hε, ?_⟩
  filter_upwards [(eventually_nearly_exists_diffeomorph h.isSmoothEmbedding hJ (h.isTamed t)
    (h.isLagrangianEmbedding t) h.isClosed_range u P hO hPO (inter_mem h𝓑
      (eventually_forall_mem_of_isHomeomorph u P hU hU'))).prod_inr _,
    eventually_of_nearLevel ha P] with x hx hx' l hl hχ
  obtain ⟨θ, hθ, hθ𝓑, hθU⟩ := hx hχ
  have hθ' := hθU θ.toHomeomorph.isHomeomorph
  have hvY {p₀ p} (hp₀ : p₀ ∈ P) (hp : p ∈ D p₀) : x.2.1.toFun (θ p) ∈ Y p₀ :=
    (mem_iInter₂.1 (hθ' p).2 p₀ hp₀).resolve_left (not_not.2 (hDK p₀ hp))
  have key {p} (hp : p ∉ O) (j) :
      |a.label x.1 x.2.1 l (θ p) j - a.label t u k p j| ≤ ε := by
    rw [hθ hp]
    exact (norm_le_pi_norm (_ : Fin N → ℝ) j).trans (hl p hp)
  refine ⟨θ, hθ𝓑, fun j hj p hp =>
    ⟨(mem_iInter.1 (hθ' p).1 j).resolve_left (not_not.2 hp), ?_⟩⟩
  by_cases hpO : p ∈ O
  swap
  · exact key hpO j
  obtain ⟨p₀, hp₀, hpp₀⟩ := mem_iUnion₂.1 hpO.1
  have hpW : u.toFun p₀ ∈ W j := by
    by_contra h0
    have h1 := mem_iInter.1 (hvY hp₀ hpp₀) j
    rw [if_neg h0] at h1
    exact h1 hp
  have hYW : Y p₀ ⊆ W j := fun x hx => by
    have h1 := mem_iInter.1 hx j
    rwa [if_pos hpW] at h1
  have hconst {f : u.carrier → ℝ} (hf : ∀ a ∈ D p₀, ∀ᶠ b in 𝓝 a, f b = f a) : f p = f (q p₀) :=
    isPreconnected_connectedComponentIn.induction₂ (fun a b => f a = f b)
      (fun a ha => nhdsWithin_le_nhds ((hf a ha).mono fun _ => Eq.symm))
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) hpp₀ (hqD p₀)
  have h1 : a.label t u k p j = a.label t u k (q p₀) j :=
    hconst (f := fun p => a.label t u k p j) fun b hb =>
      self_of_nearLevel ha j hj k b (hYW (hKY p₀ (hDK p₀ hb)))
  have h2 : a.label x.1 x.2.1 l (θ p) j = a.label x.1 x.2.1 l (θ (q p₀)) j :=
    hconst (f := fun p => a.label x.1 x.2.1 l (θ p) j) fun b hb =>
      (θ.continuous.tendsto b).eventually (hx' hχ j hj l (θ b) (hYW (hvY hp₀ hb)))
  rw [h1, h2]
  exact key (fun h => h.2 (mem_image_of_mem q hp₀)) j

/-- **Labels with finitely many values** do not change over compact sets. -/
theorem IsTamedFamily.eventually_exists_diffeomorph_eq (ha : ∀ j ∈ B, a.IsDiscreteAt W t u j)
    (k : Fin n) (P : Finset u.carrier)
    {𝓑 : Set (Σ v : BareMap (range i), u.carrier → v.carrier)} (h𝓑 : 𝓑 ∈ u.exactApproach P) :
    ∀ᶠ x in a.near t u k P, eulerCharacteristic u.carrier ≤ eulerCharacteristic x.1.2.1.carrier →
      ∃ θ : u.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ x.1.2.1.carrier,
        (⟨x.1.2.1, θ⟩ : Σ v : BareMap (range i), u.carrier → v.carrier) ∈ 𝓑 ∧
          ∀ j ∈ B, ∀ p, x.1.2.1.toFun (θ p) ∈ C j → u.toFun p ∈ W j ∧
            a.label x.1.1 x.1.2.1 x.2 (θ p) j = a.label t u k p j := by
  choose! F hF hFa using fun j hj => id (ha j hj)
  have hB := B.toFinite
  have h1 : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      a.label q.1 q.2 k p j ∈ F j := (eventually_all_finite hB).2 hFa
  have h2 : ∀ᶠ q in nearLevel σ J t u, ∀ j ∈ B, ∀ k p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, a.label q.1 q.2 k p' j = a.label q.1 q.2 k p j :=
    (eventually_all_finite hB).2 fun j hj => (ha j hj).eventually_forall_eq (hW j)
  have h3 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j ∈ B, ∀ x ∈ F j, ∀ y ∈ F j, |x - y| ≤ ε → x = y := by
    refine (eventually_all_finite hB).2 fun j hj => (eventually_all_finite (hF j hj)).2 fun x _ =>
      (eventually_all_finite (hF j hj)).2 fun y _ => ?_
    by_cases hxy : x = y
    · exact .of_forall fun _ _ => hxy
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (abs_pos.2 (sub_ne_zero.2 hxy)))]
        with ε hε hε' using absurd hε' (not_le.2 hε)
  obtain ⟨ε, h3, hε⟩ := (h3.and self_mem_nhdsWithin).exists
  have hfst : Tendsto Prod.fst (a.near t u k P) (𝓝 t ×ˢ nearly (σ t) (J t) u P) :=
    tendsto_fst.mono_left inf_le_left
  filter_upwards [h.eventually_exists_diffeomorph hW hC h2 k P h𝓑 hε,
    hfst.eventually (eventually_of_nearLevel h1 P)] with x hx hx' hχ
  obtain ⟨θ, hθ, hx⟩ := hx hχ
  refine ⟨θ, hθ, fun j hj p hp => ?_⟩
  obtain ⟨h4, h5⟩ := hx j hj p hp
  exact ⟨h4, h3 j hj _ (hx' hχ j hj _ _ ((hC j).2 hp)) _ (self_of_nearLevel h1 j hj k p h4) h5⟩

end BareCurves
