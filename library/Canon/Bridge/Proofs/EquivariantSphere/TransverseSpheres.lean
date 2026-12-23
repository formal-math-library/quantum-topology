/-
Two transverse spheres which bound no ball have a cheapest disc to exchange.
-/
import Canon.Bridge.Proofs.EquivariantSphere.DiscSurgery
import Canon.Other.Proofs.Lemmas.Topology.FiniteArcs

/-!
# Exchanging discs of transverse spheres

Two bicollared spheres which bound no ball and cross each other meet in finitely many circles,
each of which cuts either sphere into two discs.  A cheapest of these discs, with fewest circles
inside, meets the other sphere only in its rim, so surgery along it gives a sphere which bounds no
ball, made of it and a disc of the other sphere whose complement costs no less.

## Main results

* `EquivariantSphere.exists_disc_exchange`
-/

open Set Metric Topology Manifold3

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
/-- The sphere. -/
private abbrev S2 := Metric.sphere (0 : E3) 1

variable {X : Type*} [TopologicalSpace X]

/-- Two discs with common rim `C` which make up `A`. -/
private def IsDiscPair (A C D D' : Set X) : Prop :=
  ∃ d d' : closedBall (0 : E2) 1 → X, IsEmbedding d ∧ IsEmbedding d' ∧
    d '' {p | ‖(p : E2)‖ = 1} = C ∧ d' '' {p | ‖(p : E2)‖ = 1} = C ∧
    range d = D ∧ range d' = D' ∧ D ∪ D' = A ∧ D ∩ D' = C

private theorem IsDiscPair.symm {A C D D' : Set X} (h : IsDiscPair A C D D') :
    IsDiscPair A C D' D := by
  obtain ⟨d, d', hd, hd', hC, hC', hD, hD', hun, hint⟩ := h
  exact ⟨d', d, hd', hd, hC', hC, hD', hD, by rw [union_comm, hun], by rw [inter_comm, hint]⟩

/-- An embedded disc is closed and connected. -/
private theorem isConnected_range_disc [T2Space X] {d : closedBall (0 : E2) 1 → X}
    (hd : IsEmbedding d) : IsClosed (range d) ∧ IsConnected (range d) := by
  have : CompactSpace (closedBall (0 : E2) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  have : ConnectedSpace (closedBall (0 : E2) 1) := isConnected_iff_connectedSpace.1
    ((convex_closedBall 0 1).isConnected ⟨0, mem_closedBall_self zero_le_one⟩)
  exact ⟨(isCompact_range hd.continuous).isClosed, isConnected_range hd.continuous⟩

variable [T2Space X]

private theorem IsDiscPair.isClosed {A C D D' : Set X} (h : IsDiscPair A C D D') :
    IsClosed D ∧ IsClosed D' ∧ IsPreconnected D' := by
  obtain ⟨d, d', hd, hd', -, -, rfl, rfl, -, -⟩ := h
  exact ⟨(isConnected_range_disc hd).1, (isConnected_range_disc hd').1,
    (isConnected_range_disc hd').2.isPreconnected⟩

/-- Two spheres which cross meet in finitely many circles. -/
private theorem exists_circle_components {T : Set X} (hT : IsCompact T)
    (h : ∀ p ∈ T, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
      ∀ v, ψ v ∈ T ↔ v.1.1 = 0 ∧ v.1.2 = 0) :
    {K | ∃ p ∈ T, connectedComponentIn T p = K}.Finite ∧
      ∀ p ∈ T, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧
        range γ = connectedComponentIn T p := by
  choose ψ hψ hψ0 hψT using h
  have := isCompact_iff_compactSpace.1 hT
  -- the arcs of the charts
  let arc : T → ℝ → T := fun x t => ⟨ψ x x.2 ((0, 0), t), (hψT x x.2 _).2 ⟨rfl, rfl⟩⟩
  have harc : ∀ x, IsOpenEmbedding (arc x) := fun x => by
    have hemb : IsEmbedding fun t : ℝ => ψ x x.2 ((0, 0), t) :=
      (hψ x x.2).isEmbedding.comp (IsEmbedding.of_comp (by fun_prop) continuous_snd IsEmbedding.id)
    refine ⟨IsEmbedding.of_comp (Continuous.subtype_mk hemb.continuous _) continuous_subtype_val
      hemb, ?_⟩
    rw [show range (arc x) = Subtype.val ⁻¹' range (ψ x x.2) from ?_]
    · exact (hψ x x.2).isOpen_range.preimage continuous_subtype_val
    ext z
    refine ⟨fun ⟨t, ht⟩ => ⟨_, congrArg Subtype.val ht⟩, fun ⟨v, hv⟩ => ⟨v.2, Subtype.ext ?_⟩⟩
    obtain ⟨h1, h2⟩ := (hψT x x.2 v).1 (hv ▸ z.2)
    exact (congrArg (ψ x x.2) (show ((0, 0), v.2) = v from Prod.ext (Prod.ext h1.symm h2.symm) rfl)).trans hv
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : T => range (arc x))
    (fun x => (harc x).isOpen_range) fun x _ => mem_iUnion.2 ⟨x, 0, Subtype.ext (hψ0 x x.2)⟩
  have hcov : ⋃ i : t, range (arc i) = univ := eq_univ_of_univ_subset fun x _ => by
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (ht (mem_univ x))
    exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  have hfin := Canon.finite_connectedComponents_of_arcs (fun i : t => harc i) hcov
  refine ⟨?_, fun p hp => ?_⟩
  · refine ((finite_range fun q : ConnectedComponents T =>
      Subtype.val '' connectedComponent (Quotient.exists_rep q).choose)).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨ConnectedComponents.mk ⟨p, hp⟩, ?_⟩
    rw [connectedComponentIn_eq_image hp]
    exact congrArg (Subtype.val '' ·) (ConnectedComponents.coe_eq_coe.1
      (Quotient.exists_rep (ConnectedComponents.mk (⟨p, hp⟩ : T))).choose_spec)
  · rcases Canon.nonempty_homeomorph_real_or_circle_of_arcs (fun i : t => harc i) hcov ⟨p, hp⟩
      with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · have : CompactSpace (connectedComponent (⟨p, hp⟩ : T)) :=
        isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
      exact (not_compactSpace_iff.2 (inferInstanceAs (NoncompactSpace ℝ)) e.compactSpace).elim
    refine ⟨fun ζ => ((e.symm ζ : T) : X),
      continuous_subtype_val.comp (continuous_subtype_val.comp e.symm.continuous),
      fun a b hab => e.symm.injective (Subtype.ext (Subtype.ext hab)), ?_⟩
    rw [connectedComponentIn_eq_image hp, show (fun ζ => ((e.symm ζ : T) : X)) =
      Subtype.val ∘ (fun ζ => (e.symm ζ : T)) from rfl, range_comp]
    refine congrArg (Subtype.val '' ·) ?_
    rw [show (fun ζ => (e.symm ζ : T)) = Subtype.val ∘ e.symm from rfl, range_comp,
      e.symm.surjective.range_eq, image_univ, Subtype.range_coe]

/-- A circle on a bicollared sphere cuts it into two discs. -/
private theorem exists_discPair {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) {γ : Circle → X}
    (hγ : Continuous γ) (hi : Function.Injective γ) (h : range γ ⊆ range fun s => c (s, 0)) :
    ∃ D D', IsDiscPair (range fun s => c (s, 0)) (range γ) D D' := by
  have hcS : IsEmbedding fun s : S2 => c (s, 0) :=
    hc.isEmbedding.comp (IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id)
  obtain ⟨f, g, hf, hg, hfC, hgC, hint, hun⟩ :=
    Canon.exists_discs_of_homeomorph_sphere hcS.toHomeomorph.symm hγ hi h
  exact ⟨_, _, f, g, hf, hg, hfC, hgC, rfl, rfl, hun, hint.antisymm
    (subset_inter (hfC ▸ image_subset_range _ _) (hgC ▸ image_subset_range _ _))⟩

/-- Inside a disc of a bicollared sphere there are charts in which the disc is a plane. -/
private theorem exists_inner_chart {c : S2 × ℝ → X} (hc : IsOpenEmbedding c) {C D D' : Set X}
    (h : IsDiscPair (range fun s => c (s, 0)) C D D') {p : X} (hp : p ∈ D) (hpC : p ∉ C) :
    ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧ ∀ v, ψ v ∈ D ↔ v.1.2 = 0 := by
  obtain ⟨-, hD', -⟩ := h.isClosed
  obtain ⟨d, d', -, -, -, -, -, -, hun, hint⟩ := h
  obtain ⟨x, rfl⟩ := hun.subset (Or.inl hp)
  obtain ⟨g, hg, rfl⟩ := exists_sphere_plane x
  let P : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    { toFun := fun v => ((v.1.1, v.2), v.1.2)
      invFun := fun v => ((v.1.1, v.2), v.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hψ : IsOpenEmbedding (c ∘ Prod.map g id ∘ P) :=
    hc.comp ((hg.prodMap IsOpenEmbedding.id).comp P.isOpenEmbedding)
  obtain ⟨σ, hσ, hmono, hσ0, hin⟩ := exists_shrink
    (hD'.isOpen_compl.preimage hψ.continuous) fun h => hpC (hint.subset ⟨hp, h⟩)
  have hσ00 : ((σ 0, σ 0), σ 0) = (0 : (ℝ × ℝ) × ℝ) := by rw [hσ0]; rfl
  refine ⟨(c ∘ Prod.map g id ∘ P) ∘ Prod.map (Prod.map σ σ) σ,
    hψ.comp ((hσ.prodMap hσ).prodMap hσ), by simp [P, hσ0, Prod.map, Prod.mk_zero_zero],
    fun v => ?_⟩
  constructor
  · intro hv
    obtain ⟨y, hy⟩ := hun.subset (Or.inl hv)
    exact hmono.injective
      ((congrArg Prod.snd (hc.injective hy)).symm.trans hσ0.symm)
  · intro hv
    refine (hun.superset ?_).resolve_right (hin v)
    exact ⟨g (σ v.1.1, σ v.2), by simp [P, hv, hσ0, Prod.map]⟩

/-- The exchange along a disc which is cheapest and has fewest circles inside. -/
private theorem exists_exchange_of_least {β : Type*} [LinearOrder β] {c c' : S2 × ℝ → X}
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c')
    (hb' : ¬ BoundsBall (range fun s => c' (s, 0))) {A B : Set X}
    (hA : A = range fun s => c (s, 0)) (hB : B = range fun s => c' (s, 0))
    (hpair : ∀ p ∈ A ∩ B, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
      (∀ v, ψ v ∈ A ↔ v.1.1 = 0) ∧ ∀ v, ψ v ∈ B ↔ v.1.2 = 0)
    {cost : Set X → β} (hmono : Monotone cost)
    (hfin : {K | ∃ p ∈ A ∩ B, connectedComponentIn (A ∩ B) p = K}.Finite)
    (hcirc : ∀ p ∈ A ∩ B, ∃ γ : Circle → X, Continuous γ ∧ Function.Injective γ ∧
      range γ = connectedComponentIn (A ∩ B) p)
    {p₀ : X} (hp₀ : p₀ ∈ A ∩ B) {D D' : Set X}
    (hD : IsDiscPair A (connectedComponentIn (A ∩ B) p₀) D D')
    (hleast : ∀ p ∈ A ∩ B, ∀ F F', (IsDiscPair A (connectedComponentIn (A ∩ B) p) F F' ∨
      IsDiscPair B (connectedComponentIn (A ∩ B) p) F F') → cost D ≤ cost F ∧
        (cost F ≤ cost D →
          {K | (∃ q ∈ A ∩ B, connectedComponentIn (A ∩ B) q = K) ∧ K ⊆ D}.ncard ≤
            {K | (∃ q ∈ A ∩ B, connectedComponentIn (A ∩ B) q = K) ∧ K ⊆ F}.ncard)) :
    ∃ C D D' E E' : Set X, C.Nonempty ∧ C ⊆ A ∩ B ∧
      (∀ p ∈ C, connectedComponentIn (A ∩ B) p = C) ∧ IsClosed D ∧ IsClosed D' ∧ IsClosed E ∧
      IsClosed E' ∧ D ∪ D' = A ∧ D ∩ D' = C ∧ E ∪ E' = B ∧ E ∩ E' = C ∧ D ∩ B = C ∧
      cost D ≤ cost E' ∧
      (∀ p ∈ C, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
        (∀ v, ψ v ∈ A ↔ v.1.1 = 0) ∧ (∀ v, ψ v ∈ B ↔ v.1.2 = 0) ∧
        (∀ v, ψ v ∈ D ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) ∧ ∀ v, ψ v ∈ E ↔ v.1.2 = 0 ∧ 0 ≤ v.1.1) ∧
      ∃ c₃ : S2 × ℝ → X, IsOpenEmbedding c₃ ∧ (range fun s => c₃ (s, 0)) = D ∪ E ∧
        ¬ BoundsBall (range fun s => c₃ (s, 0)) := by
  set C := connectedComponentIn (A ∩ B) p₀ with hCdef
  have hCT : C ⊆ A ∩ B := connectedComponentIn_subset _ _
  have hCne : C.Nonempty := ⟨p₀, mem_connectedComponentIn hp₀⟩
  have hCq : ∀ p ∈ C, connectedComponentIn (A ∩ B) p = C := fun p hp =>
    (connectedComponentIn_eq hp).symm
  obtain ⟨hDc, hD'c, hD'p⟩ := hD.isClosed
  obtain ⟨d, d', hd, hd', hdC, hd'C, hdD, hd'D, hun, hint⟩ := id hD
  have hCD : C ⊆ D := hint.superset.trans inter_subset_left
  have hCD' : C ⊆ D' := hint.superset.trans inter_subset_right
  -- no other circle meets the disc
  have hDB : D ∩ B = C := by
    refine Subset.antisymm (fun z hz => by_contra fun hzC => ?_)
      (subset_inter hCD (hCT.trans inter_subset_right))
    have hzT : z ∈ A ∩ B := ⟨hun.subset (Or.inl hz.1), hz.2⟩
    set K := connectedComponentIn (A ∩ B) z with hK
    have hKT : K ⊆ A ∩ B := connectedComponentIn_subset _ _
    have hKC : Disjoint K C := disjoint_left.2 fun y hyK hyC => hzC <| by
      have : K = C := (connectedComponentIn_eq hyK).trans (hCq y hyC)
      exact this ▸ mem_connectedComponentIn hzT
    have hKD : K ⊆ D ∧ Disjoint K D' := by
      rcases NormalSurfaces.subset_or_subset_of_sides isPreconnected_connectedComponentIn hDc hD'c
        (fun y hy => hun.superset (hKT hy).1) hint.subset hKC with h | h
      · exact h
      · exact absurd hz.1 (disjoint_left.1 h.2 (mem_connectedComponentIn hzT))
    obtain ⟨γ, hγ, hγi, hγK⟩ := hcirc z hzT
    obtain ⟨F, G, hFG⟩ := exists_discPair hc hγ hγi
      (by rw [hγK, ← hA]; exact hKT.trans inter_subset_left)
    rw [hγK, ← hA] at hFG
    obtain ⟨hFc, hGc, -⟩ := hFG.isClosed
    obtain ⟨-, -, -, -, -, -, -, -, hFGun, hFGint⟩ := id hFG
    obtain ⟨G', F', hG', hD'F, hGD'⟩ : ∃ G' F', IsDiscPair A K G' F' ∧ D' ⊆ F' ∧
        Disjoint D' G' := by
      rcases NormalSurfaces.subset_or_subset_of_sides hD'p hFc hGc
        (fun y hy => hFGun.superset (hun.subset (Or.inr hy))) hFGint.subset hKD.2.symm with h | h
      exacts [⟨G, F, hFG.symm, h.1, h.2⟩, ⟨F, G, hFG, h.1, h.2⟩]
    have hG'un : G' ∪ F' = A := by
      obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := id hG'
      exact h
    have hGD : G' ⊆ D := fun y hy =>
      (hun.superset (hG'un.subset (Or.inl hy))).resolve_right (disjoint_right.1 hGD' hy)
    have hle := (hleast z hzT G' F' (Or.inl hG')).2 (hmono hGD)
    refine hle.not_gt (ncard_lt_ncard
      ⟨fun L hL => ⟨hL.1, hL.2.trans hGD⟩, fun h => ?_⟩ (hfin.subset fun L hL => hL.1))
    obtain ⟨y, hy⟩ := hCne
    exact disjoint_left.1 hGD' (hCD' hy) ((h ⟨⟨p₀, hp₀, rfl⟩, hCD⟩).2 hy)
  -- the charts along the circle, with the disc on the positive side
  have hside : ∀ (p : X) (ψ : (ℝ × ℝ) × ℝ → X), p ∈ C → IsOpenEmbedding ψ → ψ 0 = p →
      (∀ v, ψ v ∈ A ↔ v.1.1 = 0) → (∀ v, ψ v ∈ B ↔ v.1.2 = 0) →
      ∀ v, ψ v ∈ C ↔ v.1.1 = 0 ∧ v.1.2 = 0 := by
    intro p ψ hp hψ h0 hψA hψB v
    refine ⟨fun h => ⟨(hψA v).1 (hCT h).1, (hψB v).1 (hCT h).2⟩, fun h => ?_⟩
    have hpre : IsPreconnected (range fun t : ℝ => ψ ((0, 0), t)) :=
      isPreconnected_range (hψ.continuous.comp (by fun_prop))
    rw [← hCq p hp]
    refine hpre.subset_connectedComponentIn ⟨0, h0⟩ ?_ ⟨v.2, ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact ⟨(hψA _).2 rfl, (hψB _).2 rfl⟩
    · exact congrArg ψ (Prod.ext (Prod.ext h.1.symm h.2.symm) rfl)
  let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
    (Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.refl ℝ)
  have hchart : ∀ p ∈ C, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
      (∀ v, ψ v ∈ A ↔ v.1.1 = 0) ∧ (∀ v, ψ v ∈ B ↔ v.1.2 = 0) ∧
      (∀ v, ψ v ∈ D ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) := by
    intro p hp
    obtain ⟨ψ, hψ, h0, hψA, hψB⟩ := hpair p (hCT hp)
    have hC := hside p ψ hp hψ h0 hψA hψB
    rcases exists_half_plane (S := A) hd hd' hdC hd'C (by rw [hdD, hd'D, hun])
      (by rw [hdD, hd'D, hint]) (hψ.comp swap.isOpenEmbedding) (fun v => hψA _)
      (fun v => (hC _).trans and_comm) with h | h
    · exact ⟨ψ, hψ, h0, hψA, hψB, fun v => hdD ▸ (h (swap v))⟩
    · let neg : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
        ((Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)).prodCongr (Homeomorph.refl ℝ)
      refine ⟨ψ ∘ neg, hψ.comp neg.isOpenEmbedding, by rwa [Function.comp_apply, show neg 0 = 0 from by simp [neg, Prod.ext_iff]],
        fun v => (hψA _).trans (by simp [neg]), fun v => (hψB _).trans (by simp [neg]),
        fun v => ?_⟩
      rw [← hdD]
      exact (h (swap (neg v))).trans (by simp [swap, neg])
  -- the surgery
  obtain ⟨e, e', he, he', heun, heint, heC, he'C, c₃, hc₃, hc₃S, hc₃b⟩ :=
    exists_surgery hc' hb' hd (by rw [hdD, hdC, ← hB, hDB])
      (fun p hp hpC => by
        rw [hdC] at hpC
        obtain ⟨ψ, hψ, h0, hψD⟩ := exists_inner_chart hc (hA ▸ hD) (hdD ▸ hp) hpC
        exact ⟨ψ, hψ, h0, fun v => hdD ▸ hψD v⟩)
      (fun p hp => by
        obtain ⟨ψ, hψ, h0, -, hψB, hψD⟩ := hchart p (hdC ▸ hp)
        exact ⟨ψ, hψ, h0, hB ▸ hψB, fun v => hdD ▸ hψD v⟩)
  rw [hdC] at heC he'C heint
  rw [← hB] at heun
  have hE : IsDiscPair B C (range e') (range e) :=
    ⟨e', e, he', he, he'C, heC, rfl, rfl, (union_comm _ _).trans heun,
      (inter_comm _ _).trans heint⟩
  refine ⟨C, D, D', range e, range e', hCne, hCT, hCq, hDc, hD'c, (isConnected_range_disc he).1,
    (isConnected_range_disc he').1, hun, hint, heun, heint, hDB,
    (hleast p₀ hp₀ _ _ (Or.inr hE)).1, fun p hp => ?_, c₃, hc₃, by rw [hc₃S, hdD], hc₃b⟩
  obtain ⟨ψ, hψ, h0, hψA, hψB, hψD⟩ := hchart p hp
  rcases exists_half_plane he he' heC he'C heun heint hψ hψB
    (hside p ψ hp hψ h0 hψA hψB) with h | h
  · exact ⟨ψ, hψ, h0, hψA, hψB, hψD, h⟩
  · let neg : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      ((Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)).prodCongr (Homeomorph.refl ℝ)
    exact ⟨ψ ∘ neg, hψ.comp neg.isOpenEmbedding, by rwa [Function.comp_apply, show neg 0 = 0 from by simp [neg, Prod.ext_iff]],
      fun v => (hψA _).trans (by simp [neg]), fun v => (hψB _).trans (by simp [neg]),
      fun v => (hψD _).trans (by simp [neg]), fun v => (h _).trans (by simp [neg])⟩

/-- **A cheapest disc to exchange.**  Of two transverse spheres which bound no ball one has a disc
meeting the other only in its rim, such that with a disc of the other it makes a sphere which
bounds no ball and costs no more than the remaining disc of the other. -/
theorem exists_disc_exchange {β : Type*} [LinearOrder β] {c c' : S2 × ℝ → X}
    (hc : IsOpenEmbedding c) (hc' : IsOpenEmbedding c') {S S' : Set X}
    (hS : S = range fun s => c (s, 0)) (hS' : S' = range fun s => c' (s, 0))
    (hb : ¬ BoundsBall S) (hb' : ¬ BoundsBall S') (hne : (S ∩ S').Nonempty)
    (hpair : ∀ p ∈ S ∩ S', ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
      (∀ v, ψ v ∈ S ↔ v.1.1 = 0) ∧ ∀ v, ψ v ∈ S' ↔ v.1.2 = 0)
    (cost : Set X → β) (hmono : Monotone cost) (hfin : (range cost).Finite) :
    ∃ A B : Set X, (A = S ∧ B = S' ∨ A = S' ∧ B = S) ∧ ∃ C D D' E E' : Set X, C.Nonempty ∧
      C ⊆ A ∩ B ∧ (∀ p ∈ C, connectedComponentIn (A ∩ B) p = C) ∧ IsClosed D ∧ IsClosed D' ∧
      IsClosed E ∧ IsClosed E' ∧ D ∪ D' = A ∧ D ∩ D' = C ∧ E ∪ E' = B ∧ E ∩ E' = C ∧
      D ∩ B = C ∧ cost D ≤ cost E' ∧
      (∀ p ∈ C, ∃ ψ : (ℝ × ℝ) × ℝ → X, IsOpenEmbedding ψ ∧ ψ 0 = p ∧
        (∀ v, ψ v ∈ A ↔ v.1.1 = 0) ∧ (∀ v, ψ v ∈ B ↔ v.1.2 = 0) ∧
        (∀ v, ψ v ∈ D ↔ v.1.1 = 0 ∧ 0 ≤ v.1.2) ∧ ∀ v, ψ v ∈ E ↔ v.1.2 = 0 ∧ 0 ≤ v.1.1) ∧
      ∃ c₃ : S2 × ℝ → X, IsOpenEmbedding c₃ ∧ (range fun s => c₃ (s, 0)) = D ∪ E ∧
        ¬ BoundsBall (range fun s => c₃ (s, 0)) := by
  have : CompactSpace S2 := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hcl : ∀ {b : S2 × ℝ → X}, IsOpenEmbedding b → IsCompact (range fun s => b (s, 0)) :=
    fun {b} hb => isCompact_range (hb.continuous.comp (by fun_prop))
  obtain ⟨hK, hcirc⟩ := exists_circle_components
    ((hS ▸ hcl hc).inter_right (hS' ▸ (hcl hc').isClosed))
    fun p hp => (hpair p hp).imp fun ψ ⟨hψ, h0, h, h'⟩ =>
      ⟨hψ, h0, fun v => (mem_inter_iff _ _ _).trans (and_congr (h v) (h' v))⟩
  -- the candidates
  let Cand : Set X → Prop := fun F => ∃ p ∈ S ∩ S', ∃ F',
    IsDiscPair S (connectedComponentIn (S ∩ S') p) F F' ∨
      IsDiscPair S' (connectedComponentIn (S ∩ S') p) F F'
  obtain ⟨p₁, hp₁⟩ := hne
  obtain ⟨γ, hγ, hγi, hγC⟩ := hcirc p₁ hp₁
  obtain ⟨F₁, F₁', h₁⟩ := exists_discPair hc hγ hγi
    (by rw [hγC, ← hS]; exact (connectedComponentIn_subset _ _).trans inter_subset_left)
  obtain ⟨m, ⟨F₂, hF₂, rfl⟩, hm⟩ := exists_min_image (cost '' {F | Cand F}) id
    (hfin.subset (image_subset_range _ _))
    ⟨_, F₁, ⟨p₁, hp₁, F₁', Or.inl (by rwa [hγC, ← hS] at h₁)⟩, rfl⟩
  let cnt : Set X → ℕ := fun F =>
    {K | (∃ q ∈ S ∩ S', connectedComponentIn (S ∩ S') q = K) ∧ K ⊆ F}.ncard
  classical
  have hex : ∃ n, ∃ F, Cand F ∧ cost F ≤ cost F₂ ∧ cnt F = n := ⟨_, F₂, hF₂, le_rfl, rfl⟩
  obtain ⟨D, hDc, hDcost, hDn⟩ := Nat.find_spec hex
  have hle : ∀ F, Cand F → cost D ≤ cost F ∧ (cost F ≤ cost D → cnt D ≤ cnt F) := fun F hF =>
    ⟨hDcost.trans (hm _ ⟨F, hF, rfl⟩), fun h =>
      hDn.trans_le (Nat.find_min' hex ⟨F, hF, h.trans hDcost, rfl⟩)⟩
  obtain ⟨p₀, hp₀, D', hD | hD⟩ := hDc
  · exact ⟨S, S', Or.inl ⟨rfl, rfl⟩, exists_exchange_of_least hc hc' (hS' ▸ hb') hS hS' hpair
      hmono hK hcirc hp₀ hD fun p hp F F' hF => hle F ⟨p, hp, F', hF⟩⟩
  · refine ⟨S', S, Or.inr ⟨rfl, rfl⟩, exists_exchange_of_least hc' hc (hS ▸ hb) hS' hS
      (fun p hp => ?_) hmono (inter_comm S S' ▸ hK) (inter_comm S S' ▸ hcirc)
      (inter_comm S S' ▸ hp₀) (inter_comm S S' ▸ hD) ?_⟩
    · obtain ⟨ψ, hψ, h0, h, h'⟩ := hpair p (inter_comm S S' ▸ hp)
      exact ⟨ψ ∘ (Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.refl ℝ),
        hψ.comp (Homeomorph.isOpenEmbedding _), h0, fun v => h' _, fun v => h _⟩
    · rw [inter_comm S' S]
      exact fun p hp F F' hF => hle F ⟨p, hp, F', hF.symm⟩

end EquivariantSphere

end
