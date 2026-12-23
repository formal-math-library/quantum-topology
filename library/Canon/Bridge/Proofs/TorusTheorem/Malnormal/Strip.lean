/-
The strip function of two planes with a common translation.
-/
import Canon.Bridge.Proofs.TorusTheorem.Malnormal.PlaneChain
import Canon.Lemmas.TorusTheorem.Strip.Flux

/-!
# The strip function of two planes

The potential between two planes kept by `g` is invariant under `g`, as a third plane kept by it
shows.  Its values at the translates of a tetrahedron and at the planes form a strip function.  If
it had one value at all other planes, the chain of triangles less the jump of the potential would
bound one of the lines on its plane, and no line bounds.

## Main results

* `TorusTheorem.IsLiftedPiece.exists_strip`: the strip function.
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

/-- A triangle of the boundary on each plane. -/
theorem exists_rim_plane (u : Canon.Piece (p w₀) (manifoldBoundary 3 M)) :
    ∃ (t : (h.incidence w₀).Cell 2) (q : (h.incidence w₀).Cell 3),
      q ∈ (h.incidence w₀).coface 2 t ∧ (h.incidence w₀).rim t ≠ 0 ∧
        (h.incidence w₀).plane t = u := by
  obtain ⟨t, ⟨q, hq⟩, v, hv, hb, hu⟩ := exists_vertex_pieceAt h w₀ u
  refine ⟨t, q, (mem_cellCofaces h.covered).2 ((hq q).2 rfl), (h.rim_ne_zero_iff w₀ t).2
    (Finset.card_eq_one.2 ⟨q, by ext x; rw [mem_cellCofaces, hq, Finset.mem_singleton]⟩), ?_⟩
  exact (h.planeOf_eq w₀ t.2.1 hv hb).trans hu

variable [Canon.IsPLManifold (𝓡∂ 3) M] {g : FundamentalGroup M (p w₀)}
  {u u' : Canon.Piece (p w₀) (manifoldBoundary 3 M)}
  {n : (h.incidence w₀).Cell 3 → ℚ} {P : Canon.Piece (p w₀) (manifoldBoundary 3 M) → ℚ}
  {z : (h.incidence w₀).Orb (Subgroup.zpowers g) 2 →₀ ℚ}
  (hjump : ∀ t : (h.incidence w₀).Cell 2, ((h.incidence w₀).rim t = 0 ∨
      (h.incidence w₀).plane t ∉ ({u, u'} : Set _)) →
    (h.incidence w₀).jump n P t = (h.incidence w₀).lift (Subgroup.zpowers g) z t)

include hjump

/-- Two tetrahedra are told apart at finitely many cosets. -/
theorem cosetFinite_ne (a b : (h.incidence w₀).Cell 3) :
    CosetFinite (Subgroup.zpowers g) {x | n (x • a) ≠ n (x • b)} := by
  have key : ∀ {a b : (h.incidence w₀).Cell 3}, (CosetFinite (Subgroup.zpowers g)
      {x | n (x • a) ≠ n (x • b)}) → ∀ {c}, CosetFinite (Subgroup.zpowers g)
      {x | n (x • b) ≠ n (x • c)} → CosetFinite (Subgroup.zpowers g)
      {x | n (x • a) ≠ n (x • c)} := fun {a b} hab {c} hbc => (hab.union hbc).mono fun x hx => by
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    exact hx (hno.1.trans hno.2)
  have step : ∀ (t : (h.incidence w₀).Cell 2) (q q' : (h.incidence w₀).Cell 3),
      q ∈ (h.incidence w₀).coface 2 t → q' ∈ (h.incidence w₀).coface 2 t →
      CosetFinite (Subgroup.zpowers g) {x | n (x • q) ≠ n (x • q')} := by
    intro t q q' hq hq'
    obtain ⟨F, hF⟩ := Incidence.exists_finset_of_lift_ne z t
    refine ⟨F, fun x hx => hF x ?_⟩
    have hq₁ := (Incidence.smul_mem_coface (g := x)).2 hq
    have hq₂ := (Incidence.smul_mem_coface (g := x)).2 hq'
    obtain ⟨hrim, -⟩ := (h.isGood_incidence w₀).pair (x • t) _ hq₁ _ hq₂ fun e => hx (congrArg n e)
    rw [← hjump _ (Or.inl hrim)]
    exact Incidence.jump_ne_zero_of_ne (h.isGood_incidence w₀) hq₁ hq₂ hx
  have hall := h.eq_of_forall_adjacent
    (f := fun c : (h.incidence w₀).Cell 3 =>
      CosetFinite (Subgroup.zpowers g) {x | n (x • a) ≠ n (x • c)})
    (fun t q q' hq hq' => propext
      ⟨fun hc => key hc (step t q q' ((mem_cellCofaces h.covered).2 hq)
          ((mem_cellCofaces h.covered).2 hq')),
        fun hc => key hc (step t q' q ((mem_cellCofaces h.covered).2 hq')
          ((mem_cellCofaces h.covered).2 hq))⟩)
  exact (hall a b).mp ⟨∅, fun x hx => (hx rfl).elim⟩

/-- A tetrahedron and a plane are told apart at finitely many cosets. -/
theorem cosetFinite_ne_plane (a : (h.incidence w₀).Cell 3)
    (v : Canon.Piece (p w₀) (manifoldBoundary 3 M)) :
    CosetFinite (Subgroup.zpowers g)
      {x | x • v ∉ ({u, u'} : Set _) ∧ n (x • a) ≠ P (x • v)} := by
  obtain ⟨t, q, hq, hrim, rfl⟩ := h.exists_rim_plane w₀ v
  have hz : CosetFinite (Subgroup.zpowers g)
      {x | (h.incidence w₀).lift (Subgroup.zpowers g) z (x • t) ≠ 0} :=
    Incidence.exists_finset_of_lift_ne z t
  refine ((h.cosetFinite_ne w₀ hjump a q).union hz).mono fun x hx => ?_
  by_contra hno
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
  have hpl : (h.incidence w₀).plane (x • t) = x • (h.incidence w₀).plane t :=
    (h.incidence w₀).plane_smul x t
  refine Incidence.jump_ne_zero_of_ne_plane (P := P) (n := n) (h.isGood_incidence w₀)
    ((Incidence.smul_mem_coface (g := x)).2 hq) (by rwa [Incidence.rim_smul])
    (fun e => hx.2 (by rw [hno.1, e, hpl])) ?_
  rw [hjump _ (Or.inr (by rw [hpl]; exact hx.1))]
  exact hno.2

/-- The potential is invariant, as a third plane kept by the translation shows. -/
theorem smul_eq_and_smul_eq (hgu : g • u = u) (hgu' : g • u' = u')
    {r : Canon.Piece (p w₀) (manifoldBoundary 3 M)} (hr : g • r = r) (hru : r ∉ ({u, u'} : Set _)) :
    (∀ q, n (g • q) = n q) ∧ ∀ v, v ∉ ({u, u'} : Set _) → P (g • v) = P v := by
  have hmem : ∀ v, g • v ∈ ({u, u'} : Set _) ↔ v ∈ ({u, u'} : Set _) := fun v => by
    constructor <;> rintro (e | e)
    · exact Or.inl (MulAction.injective g (e.trans hgu.symm))
    · exact Or.inr (MulAction.injective g (e.trans hgu'.symm))
    · exact Or.inl (e ▸ hgu)
    · exact Or.inr (show g • v = u' from (Set.mem_singleton_iff.1 e) ▸ hgu')
  set D : (h.incidence w₀).Cell 3 → ℚ := fun q => n (g • q) - n q
  set DP : Canon.Piece (p w₀) (manifoldBoundary 3 M) → ℚ := fun v => P (g • v) - P v
  have hD : ∀ t : (h.incidence w₀).Cell 2, ((h.incidence w₀).rim t = 0 ∨
      (h.incidence w₀).plane t ∉ ({u, u'} : Set _)) → (h.incidence w₀).jump D DP t = 0 := by
    intro t ht
    have hgt : (h.incidence w₀).rim (g • t) = 0 ∨
        (h.incidence w₀).plane (g • t) ∉ ({u, u'} : Set _) := by
      rw [Incidence.rim_smul, show (h.incidence w₀).plane (g • t) = g • (h.incidence w₀).plane t
        from (h.incidence w₀).plane_smul g t, hmem]
      exact ht
    have hsh := Incidence.jump_smul (C := h.incidence w₀) g⁻¹ n P t
    simp only [inv_inv] at hsh
    have hlin := congrFun (Incidence.jump_linear (C := h.incidence w₀) 1 (-1)
      (fun q => n (g • q)) n (fun v => P (g • v)) P) t
    simp only [one_mul, neg_mul, ← sub_eq_add_neg] at hlin
    rw [show D = fun q => n (g • q) - n q from rfl, show DP = fun v => P (g • v) - P v from rfl,
      hlin, hsh, hjump _ hgt, hjump _ ht, sub_eq_zero]
    exact congrArg z (Incidence.cls_smul (Subgroup.mem_zpowers g) t)
  have hnbr : ∀ (t : (h.incidence w₀).Cell 2) (q q' : (h.incidence w₀).Cell 3),
      q ∈ (h.incidence w₀).coface 2 t → q' ∈ (h.incidence w₀).coface 2 t → D q = D q' :=
    fun t q q' hq hq' => by
      by_contra hne
      exact Incidence.jump_ne_zero_of_ne (P := DP) (h.isGood_incidence w₀) hq hq' hne
        (hD t (Or.inl ((h.isGood_incidence w₀).pair t q hq q' hq' (fun e => hne (e ▸ rfl))).1))
  have hcon : ∀ q q', D q = D q' := h.eq_of_forall_adjacent fun t q q' hq hq' =>
    hnbr t q q' ((mem_cellCofaces h.covered).2 hq) ((mem_cellCofaces h.covered).2 hq')
  have hval : ∀ v, v ∉ ({u, u'} : Set _) → ∀ q, D q = DP v := fun v hv q => by
    obtain ⟨t, q', hq', hrim, rfl⟩ := h.exists_rim_plane w₀ v
    rw [hcon q q']
    by_contra hne
    exact Incidence.jump_ne_zero_of_ne_plane (h.isGood_incidence w₀) hq' hrim hne
      (hD t (Or.inr hv))
  have hzero : ∀ q, D q = 0 := fun q => (hval r hru q).trans (by simp [DP, hr])
  obtain ⟨-, q₀, -⟩ := h.exists_rim_plane w₀ u
  exact ⟨fun q => sub_eq_zero.1 (hzero q),
    fun v hv => sub_eq_zero.1 ((hval v hv q₀).symm.trans (hzero q₀))⟩

end IsLiftedPiece

namespace IsLiftedPiece

variable [Canon.IsPLManifold (𝓡∂ 3) M] (h : IsLiftedPiece p K ρ coord) (w₀ : T)

include h in
/-- **The strip function of two planes.** -/
theorem exists_strip
    (hS : IsPlaneSystem (FundamentalGroup M (p w₀)) (Canon.Piece (p w₀) (manifoldBoundary 3 M)))
    (hnv : ∀ u v : Canon.Piece (p w₀) (manifoldBoundary 3 M),
      (MulAction.stabilizer (FundamentalGroup M (p w₀)) u).relIndex
        (MulAction.stabilizer (FundamentalGroup M (p w₀)) v) ≠ 0 → u = v)
    {g : FundamentalGroup M (p w₀)} (hg : g ≠ 1)
    {u u' : Canon.Piece (p w₀) (manifoldBoundary 3 M)} (hgu : g • u = u) (hgu' : g • u' = u')
    (hne : u ≠ u') :
    ∃ ν Φ, IsStrip g {u, u'} ν Φ ∧
      ∃ v v', v ∉ ({u, u'} : Set _) ∧ v' ∉ ({u, u'} : Set _) ∧ Φ v ≠ Φ v' := by
  have : T2Space M := Canon.IsPLManifold.toT2Space (𝓡∂ 3)
  have hord : ∀ i : ℤ, g ^ i = 1 → i = 0 := fun i hi => by
    by_contra hne'
    exact hS.torsion_free g hg (isOfFinOrder_iff_zpow_eq_one.2 ⟨i, hne', hi⟩)
  -- a third plane
  obtain ⟨a, hau, ha⟩ := exists_independent hS hgu
  have hca : Commute g a := commute_of_smul_eq hS hgu hau
  have hr : g • a • u' = a • u' := by rw [smul_smul, hca.eq, mul_smul, hgu']
  have hru : a • u' ∉ ({u, u'} : Set _) := by
    rintro (e | e)
    · exact hne (MulAction.injective a (e.trans hau.symm)).symm
    · exact hne (eq_of_independent hS hnv hg hgu hau hgu' (Set.mem_singleton_iff.1 e) ha)
  obtain ⟨z, c, c', hz, hc, hc', hnb⟩ := h.exists_planeChain w₀ hord hgu hgu'
  obtain ⟨n, P, hjump⟩ := h.exists_planePotential w₀ hz hc hc'
  obtain ⟨hn, hP⟩ := h.smul_eq_and_smul_eq w₀ hjump hgu hgu' hr hru
  obtain ⟨-, q₀, -⟩ := h.exists_rim_plane w₀ u
  refine ⟨fun x => n (x • q₀), P,
    { map_mul := fun x => by rw [mul_smul]; exact hn _
      map_smul := hP
      smul_eq := by rintro v (rfl | rfl) <;> assumption
      jump := fun s => (h.cosetFinite_ne w₀ hjump (s • q₀) q₀).mono fun x hx e =>
        hx ((congrArg n (mul_smul x s q₀)).trans e)
      near := h.cosetFinite_ne_plane w₀ hjump q₀ }, ?_⟩
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  set k := P (a • u') with hk
  have hPk : ∀ v, v ∉ ({u, u'} : Set _) → P v = k := fun v hv => hall v _ hv hru
  have hzp : ∀ (i : ℤ) (q : (h.incidence w₀).Cell 3), n (g ^ i • q) = n q := fun i => by
    induction i using Int.induction_on with
    | zero => intro q; rw [zpow_zero, one_smul]
    | succ j ih => intro q; rw [zpow_add_one, mul_smul, ih, hn]
    | pred j ih =>
      intro q
      rw [zpow_sub_one, mul_smul, ih]
      simpa using (hn (g⁻¹ • q)).symm
  have hnk : ∀ b : (h.incidence w₀).Cell 3, CosetFinite (Subgroup.zpowers g) {x | n (x • b) ≠ k}
      := fun b => by
    refine (((h.cosetFinite_ne_plane w₀ hjump b u).union
      (h.cosetFinite_ne_plane w₀ hjump b u')).union
      (h.cosetFinite_ne_plane w₀ hjump b (a • u'))).mono fun x hx => ?_
    have hsome : ∀ v, x • v ∉ ({u, u'} : Set _) → x • v ∉ ({u, u'} : Set _) ∧
        n (x • b) ≠ P (x • v) := fun v hv => ⟨hv, fun e => hx (e.trans (hPk _ hv))⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hru
    by_cases h1 : x • u ∈ ({u, u'} : Set _)
    · by_cases h2 : x • u' ∈ ({u, u'} : Set _)
      · refine Or.inr (hsome _ fun h3 => ?_)
        have inj := MulAction.injective (β := Canon.Piece (p w₀) (manifoldBoundary 3 M)) x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2 h3
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3
        exacts [hne (inj (h1.trans h2.symm)), hne (inj (h1.trans h2.symm)),
          hru.1 (inj (h3.trans h1.symm)), hru.2 (inj (h3.trans h2.symm)),
          hru.2 (inj (h3.trans h2.symm)), hru.1 (inj (h3.trans h1.symm)),
          hne (inj (h1.trans h2.symm)), hne (inj (h1.trans h2.symm))]
      · exact Or.inl (Or.inr (hsome _ h2))
    · exact Or.inl (Or.inl (hsome _ h1))
  obtain ⟨F₃, hF₃⟩ := h.finite_orbits w₀ 3
  choose F hF using hnk
  obtain ⟨w, hw⟩ := Incidence.exists_lift_eq (C := h.incidence w₀) (H := Subgroup.zpowers g)
    (z := fun q => (h.incidence w₀).weight q * (n q - k))
    (fun f hf q => by
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      rw [show (h.incidence w₀).weight (g ^ i • q) = (h.incidence w₀).weight q from
        (h.incidence w₀).weight_smul _ q]
      rw [hzp i q])
    (F₃.biUnion fun b => (F b).image fun f => f • b) fun q hq => by
      obtain ⟨x, b, hb, rfl⟩ := hF₃ q
      obtain ⟨f, hf, hxf⟩ := hF b x (fun e => hq (by simp [e]))
      exact ⟨x * f⁻¹, hxf, f • b, Finset.mem_biUnion.2 ⟨b, hb, Finset.mem_image_of_mem _ hf⟩,
        by rw [← mul_smul, inv_mul_cancel_right]⟩
  set d := z - (h.incidence w₀).dorb (Subgroup.zpowers g) 2 w
  have hd : ∀ t : (h.incidence w₀).Cell 2, (h.incidence w₀).lift (Subgroup.zpowers g) d t ≠ 0 →
      (h.incidence w₀).rim t ≠ 0 ∧ (h.incidence w₀).plane t ∈ ({u, u'} : Set _) := by
    intro t ht
    by_contra hno
    rw [not_and_or, not_not] at hno
    refine ht ?_
    have e1 : (h.incidence w₀).lift (Subgroup.zpowers g) d t = (h.incidence w₀).lift
        (Subgroup.zpowers g) z t -
        (h.incidence w₀).dhat 2 ((h.incidence w₀).lift (Subgroup.zpowers g) w) t := by
      rw [Incidence.dhat_lift]
      exact Finsupp.sub_apply z _ _
    have e2 := hjump t hno
    rw [Incidence.jump] at e2
    rw [e1, hw, ← e2]
    have e3 : (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * (n q - k)) t =
        (h.incidence w₀).dhat 2 (fun q => (h.incidence w₀).weight q * n q) t -
          k * (h.incidence w₀).rim t := by
      simp only [Incidence.dhat, Incidence.rim, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ => by ring
    rw [e3]
    rcases hno with h0 | hv
    · rw [h0]; ring
    · rw [hPk _ hv]; ring
  let d' := d.filter fun o => (h.incidence w₀).plane (Quotient.out o) = u
  have hout : ∀ t : (h.incidence w₀).Cell 2,
      (h.incidence w₀).plane (Quotient.out ((h.incidence w₀).cls (Subgroup.zpowers g) t)) = u ↔
        (h.incidence w₀).plane t = u := fun t => by
    obtain ⟨hs, he⟩ := Incidence.shift_spec (H := Subgroup.zpowers g) t
    conv_rhs => rw [← he, show (h.incidence w₀).plane ((h.incidence w₀).shift (Subgroup.zpowers g)
        t •
      Quotient.out ((h.incidence w₀).cls (Subgroup.zpowers g) t)) = _ from (h.incidence
          w₀).plane_smul _ _]
    have hfix : (h.incidence w₀).shift (Subgroup.zpowers g) t • u = u :=
      (Subgroup.zpowers_le (H := MulAction.stabilizer _ u)).2 hgu hs
    exact ⟨fun e => by rw [e, hfix], fun e => MulAction.injective _ (e.trans hfix.symm)⟩
  refine hnb d' (Incidence.lift_injective (funext fun e => ?_))
  rw [← Incidence.dhat_lift]
  have hd' : ∀ t, (h.incidence w₀).lift (Subgroup.zpowers g) d' t =
      if (h.incidence w₀).plane t = u then (h.incidence w₀).lift (Subgroup.zpowers g) d t else 0
          := fun t => by
    show d' _ = _
    rw [Finsupp.filter_apply]
    exact if_congr (hout t) rfl rfl
  have hde : (h.incidence w₀).dhat 1 ((h.incidence w₀).lift (Subgroup.zpowers g) d) e =
      (h.incidence w₀).lift (Subgroup.zpowers g) c e - (h.incidence w₀).lift (Subgroup.zpowers g)
          c' e := by
    rw [Incidence.dhat_lift, map_sub, hz]
    have hdd : (h.incidence w₀).dorb (Subgroup.zpowers g) 1 ((h.incidence w₀).dorb
        (Subgroup.zpowers g) 2 w) = 0 := by
      obtain ⟨w, rfl⟩ := Incidence.push_cls_surjective w
      rw [← Incidence.push_d, ← Incidence.push_d, Incidence.d_d, map_zero]
    rw [hdd, sub_zero]
    exact Finsupp.sub_apply c c' _
  have hplane : ∀ {t : (h.incidence w₀).Cell 2},
      t ∈ (h.incidence w₀).coface 1 e → ∀ {v}, h.OnPlane w₀ v (e : LiftedCell p K ρ 1).1 →
      (h.incidence w₀).plane t = v := fun {t} ht {v} hv => by
    obtain ⟨x, hx⟩ : (e : LiftedCell p K ρ 1).1.Nonempty := Finset.card_pos.1 (by rw [e.2.2]; omega)
    exact hv.planeOf_eq hx t.2.1 ((mem_cellCofaces h.covered).1 ht hx)
  by_cases hp : ∃ t ∈ (h.incidence w₀).coface 1 e, (h.incidence w₀).lift (Subgroup.zpowers g) d' t
      ≠ 0
  · obtain ⟨t₀, ht₀, hne₀⟩ := hp
    have hu₀ : (h.incidence w₀).plane t₀ = u := by
      by_contra e0
      exact hne₀ (by rw [hd', if_neg e0])
    have hon : h.OnPlane w₀ u (e : LiftedCell p K ρ 1).1 := fun x hx => by
      have hd₀ : (h.incidence w₀).lift (Subgroup.zpowers g) d t₀ ≠ 0 := by rwa [hd', if_pos hu₀]
          at hne₀
      have hxt := (mem_cellCofaces h.covered).1 ht₀ hx
      obtain ⟨-, -, -, -, hv⟩ | ⟨-, -, -, -, e'⟩ := h.rim_cases w₀ t₀
      · exact ⟨hv x hxt, (h.planeOf_eq w₀ t₀.2.1 hxt (hv x hxt)).symm.trans hu₀⟩
      · exact absurd e' (hd t₀ hd₀).1
    have hc'0 : (h.incidence w₀).lift (Subgroup.zpowers g) c' e = 0 := by
      by_contra he
      exact hne ((hplane ht₀ hon).symm.trans (hplane ht₀ (hc' e he).1))
    rw [show (h.incidence w₀).lift (Subgroup.zpowers g) c e = (h.incidence w₀).dhat 1
        ((h.incidence w₀).lift (Subgroup.zpowers g) d) e by
      rw [hde, hc'0, sub_zero]]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [hd', if_pos (hplane ht hon)]
  · have hzero : ∀ t ∈ (h.incidence w₀).coface 1 e, (h.incidence w₀).lift (Subgroup.zpowers g) d'
        t = 0 :=
      fun t ht => by_contra fun hh => hp ⟨t, ht, hh⟩
    rw [show (h.incidence w₀).dhat 1 ((h.incidence w₀).lift (Subgroup.zpowers g) d') e = 0 from
      Finset.sum_eq_zero fun t ht => by rw [hzero t ht, zero_mul]]
    by_contra hce
    have hon := (hc e (Ne.symm hce)).1
    have hc'0 : (h.incidence w₀).lift (Subgroup.zpowers g) c' e = 0 := by
      by_contra he
      obtain ⟨x, hx⟩ : (e : LiftedCell p K ρ 1).1.Nonempty :=
        Finset.card_pos.1 (by rw [e.2.2]; omega)
      obtain ⟨_, e1⟩ := hon x hx
      obtain ⟨_, e2⟩ := (hc' e he).1 x hx
      exact hne (e1.symm.trans e2)
    refine hce (Eq.trans ?_ (show (h.incidence w₀).dhat 1
      ((h.incidence w₀).lift (Subgroup.zpowers g) d) e =
        (h.incidence w₀).lift (Subgroup.zpowers g) c e by rw [hde, hc'0, sub_zero]))
    refine (Finset.sum_eq_zero fun t ht => ?_).symm
    have := hzero t ht
    rw [hd', if_pos (hplane ht hon)] at this
    rw [this, zero_mul]

end IsLiftedPiece

end TorusTheorem
