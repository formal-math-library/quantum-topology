/-
Chains of triangles between two planes with a common translation.
-/
import Canon.Bridge.Proofs.AnnulusLemma.EdgeChain
import Canon.Bridge.Proofs.TorusTheorem.Homology.Good
import Canon.Lemmas.Manifold3.AnnulusLemma.LineChain

/-!
# Chains between two planes with a common translation

Let `g` keep two different planes of a lifted piece.  In each a chain of edges joins a vertex to
its translate, and modulo the powers of `g` the difference of the two is the boundary of a chain
of triangles, while neither bounds.  The chain of triangles is the jump of a potential on the
tetrahedra and the planes, except at the triangles of the two planes.

## Main results

* `TorusTheorem.IsLiftedPiece.exists_planeChain`: the chain of triangles.
* `TorusTheorem.IsLiftedPiece.exists_planePotential`: the potential.
-/

open Set Topology Geometry Finsupp
open Canon (manifoldBoundary)
open scoped Manifold Classical

noncomputable section

namespace TorusTheorem

attribute [local instance] pointOrder

open Canon.SphereTheorem (IsCoveredPolyhedron liftedFaces outside)

variable {M T E : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [TopologicalSpace T] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p : T → M} {K : SimplicialComplex ℝ E} {ρ : E → M} {coord : M → E}

namespace IsLiftedPiece

variable (h : IsLiftedPiece p K ρ coord) (w₀ : T)

/-- All the points of a set of the covering are on one plane. -/
def OnPlane (u : Canon.Piece (p w₀) (manifoldBoundary 3 M)) (a : Finset T) : Prop :=
  ∀ v ∈ a, ∃ hb : p v ∈ manifoldBoundary 3 M, h.universal.pieceAt w₀ _ v hb = u

variable {h w₀}

/-- The plane of a lifted face with a vertex on a plane is that plane. -/
theorem OnPlane.planeOf_eq {u : Canon.Piece (p w₀) (manifoldBoundary 3 M)} {a b : Finset T}
    (ha : h.OnPlane w₀ u a) {v : T} (hva : v ∈ a) (hb : b ∈ liftedFaces p K ρ) (hvb : v ∈ b) :
    h.planeOf w₀ b = u := by
  obtain ⟨hv, hu⟩ := ha v hva
  exact (h.planeOf_eq w₀ hb hvb hv).trans hu

/-- An edge on a plane is on a triangle of the boundary. -/
theorem OnPlane.exists_rim {u : Canon.Piece (p w₀) (manifoldBoundary 3 M)}
    {e : Finset T} {z : T} (hz : p z ∈ manifoldBoundary 3 M)
    (he : e ⊆ carrier p K ρ z) (hu : h.universal.pieceAt w₀ _ z hz = u) :
    h.OnPlane w₀ u e ∧ ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ e ⊆ t.1 := by
  have hzo : p z ∈ outside K ρ := h.outside_eq ▸ hz
  refine ⟨fun v hv => ?_, ?_⟩
  · have hj := joinedIn_carrier h.covered h.image_space hzo (he hv)
    refine ⟨h.outside_eq ▸ hj.source_mem, ?_⟩
    rw [← hu]
    exact (h.universal.pieceAt_eq_iff w₀ _ _).2 (h.outside_eq ▸ hj)
  · obtain ⟨t, ht, q, hq⟩ := exists_boundaryCell h.covered h.image_space hzo
    refine ⟨t, (h.rim_ne_zero_iff w₀ t).2 (Finset.card_eq_one.2 ⟨q, ?_⟩), he.trans ht⟩
    ext x
    rw [mem_cellCofaces, hq, Finset.mem_singleton]

variable (h w₀)

/-- A plane kept by `g` carries a chain of edges from a vertex to its translate. -/
theorem exists_line {g : FundamentalGroup M (p w₀)}
    {u : Canon.Piece (p w₀) (manifoldBoundary 3 M)} (hg : g • u = u) :
    ∃ (v : (h.incidence w₀).Cell 0) (s : (h.incidence w₀).Cell 1 →₀ ℚ),
      (h.incidence w₀).d 0 s = single (g • v) 1 - single v 1 ∧
      ∀ e ∈ s.support, h.OnPlane w₀ u (e : LiftedCell p K ρ 1).1 ∧
        ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧
          (e : LiftedCell p K ρ 1).1 ⊆ t.1 := by
  have := h.universal.simplyConnectedSpace
  have := locallyPathConnectedSpace_cover h
  set δ := (deckLoopEquiv h.universal w₀).symm g with hδ
  have hδg : h.universal.deckLoop w₀ δ = g := by
    rw [← deckLoopEquiv_apply, hδ, MulEquiv.apply_symm_apply]
  obtain ⟨z, hz, hzu⟩ := h.universal.exists_pieceAt_eq w₀ u
  have hz' : p (δ • z) ∈ manifoldBoundary 3 M := (δ.2 z).symm ▸ hz
  have hj : JoinedIn (p ⁻¹' manifoldBoundary 3 M) z (δ • z) :=
    (h.universal.pieceAt_eq_iff w₀ hz hz').1 (by
      rw [pieceAt_smul h.universal w₀ δ hz, hδg, hzu, hg])
  let Γ : Path z (δ • z) := hj.somePath
  obtain ⟨x, hx⟩ := carrier_nonempty h.covered h.image_space z
  let v : LiftedCell p K ρ 0 := ⟨{x}, IsCoveredPolyhedron.down_closed
    (carrier_mem h.covered h.image_space z) (Finset.singleton_subset_iff.2 hx)
    (Finset.singleton_nonempty x), Finset.card_singleton x⟩
  have hv : v.1 ⊆ carrier p K ρ z := Finset.singleton_subset_iff.2 hx
  let v' : LiftedCell p K ρ 0 := ((h.incidence w₀).action 0).smul g v
  obtain ⟨s, hs, hs'⟩ := exists_edgeChain h.covered h.image_space Γ hv (v := v') (by
    rw [show v'.1 = v.1.image (δ • ·) from rfl, carrier_smul h.covered h.image_space]
    exact Finset.image_subset_image hv)
  refine ⟨v, s, hs, fun e he => ?_⟩
  obtain ⟨l, hl⟩ := hs' e he
  have hl' : p (Γ l) ∈ manifoldBoundary 3 M := hj.somePath_mem l
  refine OnPlane.exists_rim hl' hl (hzu ▸ ((h.universal.pieceAt_eq_iff w₀ hz hl').2 ?_).symm)
  refine ⟨(Γ.truncateOfLE (show (0 : ℝ) ≤ l by exact l.2.1)).cast (by simp) (by simp), fun t => ?_⟩
  exact hj.somePath_mem _

/-- A cell where the chain of orbits of a finite chain is not zero is a translate of one of it,
and on the plane of that one. -/
theorem onPlane_of_lift_ne {g : FundamentalGroup M (p w₀)}
    {u : Canon.Piece (p w₀) (manifoldBoundary 3 M)} (hg : g • u = u)
    {s : (h.incidence w₀).Cell 1 →₀ ℚ}
    (hs : ∀ e ∈ s.support, h.OnPlane w₀ u (e : LiftedCell p K ρ 1).1 ∧
      ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ (e : LiftedCell p K ρ 1).1 ⊆ t.1)
    {x : LiftedCell p K ρ 1}
    (hx : (h.incidence w₀).lift (Subgroup.zpowers g)
      (push ((h.incidence w₀).cls (Subgroup.zpowers g)) s) x ≠ 0) :
    h.OnPlane w₀ u x.1 ∧ ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ x.1 ⊆ t.1 := by
  have := h.universal.simplyConnectedSpace
  have := locallyPathConnectedSpace_cover h
  obtain ⟨e, he, hce⟩ := Finset.mem_image.1
    (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hx))
  obtain ⟨f, hf, rfl⟩ := Incidence.cls_eq_iff.1 hce
  obtain ⟨hu, t, ht, het⟩ := hs e he
  set δ := (deckLoopEquiv h.universal w₀).symm f with hδ
  have hδf : h.universal.deckLoop w₀ δ = f := by
    rw [← deckLoopEquiv_apply, hδ, MulEquiv.apply_symm_apply]
  refine ⟨fun v hv => ?_, ((h.incidence w₀).action 2).smul f t,
    fun e => ht ((Incidence.rim_smul (C := h.incidence w₀) f t).symm.trans e),
    Finset.image_subset_image het⟩
  obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.1 hv
  obtain ⟨hb, hbu⟩ := hu v₀ hv₀
  refine ⟨(δ.2 v₀).symm ▸ hb, ?_⟩
  rw [pieceAt_smul h.universal w₀ δ hb, hδf, hbu]
  exact (Subgroup.zpowers_le (H := MulAction.stabilizer _ u)).2 hg hf

/-- **The chain between two planes.**  Modulo the powers of `g` the lines of two planes kept by it
differ by a boundary, and neither bounds. -/
theorem exists_planeChain [T2Space M] {g : FundamentalGroup M (p w₀)}
    (hord : ∀ i : ℤ, g ^ i = 1 → i = 0) {u u' : Canon.Piece (p w₀) (manifoldBoundary 3 M)}
    (hu : g • u = u) (hu' : g • u' = u') :
    ∃ (z : (h.incidence w₀).Orb (Subgroup.zpowers g) 2 →₀ ℚ)
      (c c' : (h.incidence w₀).Orb (Subgroup.zpowers g) 1 →₀ ℚ),
      (h.incidence w₀).dorb (Subgroup.zpowers g) 1 z = c - c' ∧
      (∀ x : LiftedCell p K ρ 1, (h.incidence w₀).lift (Subgroup.zpowers g) c x ≠ 0 →
        h.OnPlane w₀ u x.1 ∧ ∃ t : LiftedCell p K ρ 2,
          (h.incidence w₀).rim t ≠ 0 ∧ x.1 ⊆ t.1) ∧
      (∀ x : LiftedCell p K ρ 1, (h.incidence w₀).lift (Subgroup.zpowers g) c' x ≠ 0 →
        h.OnPlane w₀ u' x.1 ∧ ∃ t : LiftedCell p K ρ 2,
          (h.incidence w₀).rim t ≠ 0 ∧ x.1 ⊆ t.1) ∧
      ∀ d, (h.incidence w₀).dorb (Subgroup.zpowers g) 1 d ≠ c := by
  obtain ⟨v, s, hs, hon⟩ := h.exists_line w₀ hu
  obtain ⟨v', s', hs', hon'⟩ := h.exists_line w₀ hu'
  obtain ⟨z, hz⟩ := Incidence.exists_dorb_eq_sub (h.exact_zero w₀) (h.exact_one w₀) hs hs'
  exact ⟨z, _, _, hz, fun x => h.onPlane_of_lift_ne w₀ hu hon,
    fun x => h.onPlane_of_lift_ne w₀ hu' hon',
    fun d hd => one_ne_zero (α := ℚ)
      (Incidence.eq_zero_of_dorb_eq_smul hord hs (hd.trans (one_smul ℚ _).symm))⟩

/-- **The potential between two planes.**  A chain of triangles whose boundary lies on two planes
is the jump of a potential, except at the triangles of these planes. -/
theorem exists_planePotential [T2Space M] {g : FundamentalGroup M (p w₀)}
    {u u' : Canon.Piece (p w₀) (manifoldBoundary 3 M)}
    {z : (h.incidence w₀).Orb (Subgroup.zpowers g) 2 →₀ ℚ}
    {c c' : (h.incidence w₀).Orb (Subgroup.zpowers g) 1 →₀ ℚ}
    (hz : (h.incidence w₀).dorb (Subgroup.zpowers g) 1 z = c - c')
    (hc : ∀ x : LiftedCell p K ρ 1, (h.incidence w₀).lift (Subgroup.zpowers g) c x ≠ 0 →
      h.OnPlane w₀ u x.1 ∧ ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ x.1 ⊆ t.1)
    (hc' : ∀ x : LiftedCell p K ρ 1, (h.incidence w₀).lift (Subgroup.zpowers g) c' x ≠ 0 →
      h.OnPlane w₀ u' x.1 ∧ ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ x.1 ⊆ t.1) :
    ∃ n P, ∀ t : LiftedCell p K ρ 2, ((h.incidence w₀).rim t = 0 ∨
        (h.incidence w₀).plane t ∉ ({u, u'} : Set _)) →
      (h.incidence w₀).jump n P t = (h.incidence w₀).lift (Subgroup.zpowers g) z t := by
  set zh : LiftedCell p K ρ 2 → ℚ := (h.incidence w₀).lift (Subgroup.zpowers g) z with hzh
  have hbd : ∀ e : LiftedCell p K ρ 1, (h.incidence w₀).dhat 1 zh e ≠ 0 →
      (h.OnPlane w₀ u e.1 ∨ h.OnPlane w₀ u' e.1) ∧
        ∃ t : LiftedCell p K ρ 2, (h.incidence w₀).rim t ≠ 0 ∧ e.1 ⊆ t.1 := fun e hne => by
    rw [hzh, Incidence.dhat_lift, hz] at hne
    by_cases he : (h.incidence w₀).lift (Subgroup.zpowers g) c e = 0
    · have he' : (h.incidence w₀).lift (Subgroup.zpowers g) c' e ≠ 0 := fun e' => hne (by
        simp only [Incidence.lift, Finsupp.sub_apply] at he e' ⊢
        rw [he, e', sub_zero])
      exact ⟨Or.inr (hc' e he').1, (hc' e he').2⟩
    · exact ⟨Or.inl (hc e he).1, (hc e he).2⟩
  obtain ⟨n, hn⟩ := h.exists_interiorPotential w₀ zh fun e he => by
    by_contra hne
    obtain ⟨-, t, ht, het⟩ := hbd e hne
    exact he t ht het
  set M' := h.rimValue w₀ n zh
  let good : T → Prop := fun v => ∀ hb : p v ∈ manifoldBoundary 3 M,
    h.universal.pieceAt w₀ _ v hb ∉ ({u, u'} : Set _)
  have hM : ∀ {v : T} {t t' : LiftedCell p K ρ 2}, good v → (h.incidence w₀).rim t ≠ 0 →
      (h.incidence w₀).rim t' ≠ 0 →
      v ∈ t.1 → v ∈ t'.1 → M' t = M' t' := fun {v} _ _ hv => h.rimValue_eq_of_mem w₀ hn
    (v := v) fun e hve => by
      by_contra hne
      rcases (hbd e hne).1 with ho | ho <;> obtain ⟨hb, e'⟩ := ho v hve
      · exact hv hb (Or.inl e')
      · exact hv hb (Or.inr e')
  let ψ : T → ℚ := fun v =>
    if hv : good v ∧ ∃ t, (h.incidence w₀).rim t ≠ 0 ∧ v ∈ (t : LiftedCell p K ρ 2).1 then M'
        hv.2.choose else 0
  have hψ : ∀ {v : T} {t : LiftedCell p K ρ 2}, (h.incidence w₀).rim t ≠ 0 → v ∈ t.1 → good v → ψ
      v = M' t :=
    fun {v t} ht hv hg => by
      have hex : good v ∧ ∃ t, (h.incidence w₀).rim t ≠ 0 ∧ v ∈ (t : LiftedCell p K ρ 2).1 := ⟨hg,
          t, ht, hv⟩
      simp only [ψ, dif_pos hex]
      exact hM hg hex.2.choose_spec.1 ht hex.2.choose_spec.2 hv
  have hconst : ∀ t : LiftedCell p K ρ 2, (∃ q : LiftedCell p K ρ 3,
      ∀ x : LiftedCell p K ρ 3, t.1 ⊆ x.1 ↔ x = q) → ∀ a ∈ t.1, ∀ b ∈ t.1, ψ a = ψ b := by
    rintro t ⟨q, hq⟩ a ha b hb
    have ht : (h.incidence w₀).rim t ≠ 0 := (h.rim_ne_zero_iff w₀ t).2 (Finset.card_eq_one.2
      ⟨q, by ext x; rw [mem_cellCofaces, hq, Finset.mem_singleton]⟩)
    have hgood : ∀ {a b : T}, a ∈ t.1 → b ∈ t.1 → good a → good b := fun {a b} ha hb hga hbb => by
      obtain ⟨-, -, -, -, hv⟩ | ⟨-, -, -, -, e⟩ := h.rim_cases w₀ t
      swap
      · exact absurd e ht
      rw [← h.planeOf_eq w₀ t.2.1 hb hbb, h.planeOf_eq w₀ t.2.1 ha (hv a ha)]
      exact hga (hv a ha)
    by_cases hga : good a
    · rw [hψ ht ha hga, hψ ht hb (hgood ha hb hga)]
    · have hgb : ¬ good b := fun e => hga (hgood hb ha e)
      simp only [ψ, hga, hgb, false_and, dif_neg, not_false_eq_true]
  choose tP htP vP hvP hbP heP using exists_vertex_pieceAt h w₀
  refine ⟨n, fun x => ψ (vP x), fun t ht => ?_⟩
  show (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t - (h.incidence w₀).rim
      t * ψ (vP (h.planeOf w₀ t.1)) = zh t
  by_cases h0 : (h.incidence w₀).rim t = 0
  · rw [hn t h0, h0, zero_mul, sub_zero]
  obtain ⟨v, hv⟩ : t.1.Nonempty := Finset.card_pos.1 (by rw [t.2.2]; omega)
  obtain ⟨-, -, -, -, hb⟩ | ⟨-, -, -, -, e⟩ := h.rim_cases w₀ t
  swap
  · exact absurd e h0
  have hpv := h.planeOf_eq w₀ t.2.1 hv (hb v hv)
  have hgood : good v := fun _ => hpv ▸ ht.resolve_left h0
  have hp := (heP (h.planeOf w₀ t.1)).trans hpv
  rw [eq_of_joinedIn_outside h.covered h.image_space hconst (tP _).2.1 t.2.1 (hvP _) hv
    (h.outside_eq.symm ▸ (h.universal.pieceAt_eq_iff w₀ _ _).1 hp), hψ h0 hv hgood]
  simp only [M', IsLiftedPiece.rimValue, mul_div_cancel₀ _ h0, sub_sub_cancel]

end IsLiftedPiece

end TorusTheorem
