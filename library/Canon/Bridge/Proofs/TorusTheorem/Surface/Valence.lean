/-
An element centralising a part of finite index of the edge group of a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Centralised edge groups in a tree with one orbit of edges

A group acts on a tree with one orbit of edges, the group of an edge has no free abelian subgroup
of rank two, some vertex group has one, and two edges at a vertex with commensurable groups are
the only edges there.  Then no element moves an edge, also in its square, and centralises a
subgroup of finite index of the group of that edge: a vertex with a free abelian group of rank
two has no two such edges, and each edge has such an end, so the first vertex of the geodesic to
the translate swaps the edge and the translate.

## Main results

* `TorusTheorem.false_of_centralized_edge`
-/

open MulAction

namespace TorusTheorem

variable {V E G : Type*} [Group G] [MulAction G V] [MulAction G E]

/-- The vertex has a free abelian group of rank two in its stabiliser. -/
private abbrev HasPlane (G : Type*) [Group G] [MulAction G V] (v : V) : Prop :=
  ∃ φ : Multiplicative (ℤ × ℤ) →* G, Function.Injective φ ∧ ∀ x, φ x • v = v

/-- **An edge group centralised in part by a translation is impossible.** -/
theorem false_of_centralized_edge {T : SimpleGraph V} (hT : T.IsTree) (mi pl : E → V)
    (hmi : ∀ (g : G) e, mi (g • e) = g • mi e) (hpl : ∀ (g : G) e, pl (g • e) = g • pl e)
    (hadj : ∀ u v, T.Adj u v ↔ ∃ e, (mi e = u ∧ pl e = v) ∨ (mi e = v ∧ pl e = u))
    (hends : ∀ e e', mi e = mi e' → pl e = pl e' → e = e')
    (horb : ∀ e e' : E, ∃ g : G, g • e = e') (e₀ : E)
    (hno : ¬ ∃ φ : Multiplicative (ℤ × ℤ) →* G,
      Function.Injective φ ∧ ∀ x, φ x • e₀ = e₀)
    (hval : ∀ (u : V) (a b : E), (mi a = u ∨ pl a = u) → (mi b = u ∨ pl b = u) → a ≠ b →
      (stabilizer G a ⊓ stabilizer G b).relIndex (stabilizer G b) ≠ 0 →
      ∀ e, (mi e = u ∨ pl e = u) → e = a ∨ e = b)
    {v₀ : V} (hv₀ : ∃ φ : Multiplicative (ℤ × ℤ) →* G, Function.Injective φ ∧ ∀ x, φ x • v₀ = v₀)
    {c : G} {K : Subgroup G} (hK : K ≤ stabilizer G e₀)
    (hKi : K.relIndex (stabilizer G e₀) ≠ 0) (hc : ∀ k ∈ K, Commute c k)
    (h1 : c • e₀ ≠ e₀) (h2 : c • c • e₀ ≠ e₀) : False := by
  let inc : V → E → Prop := fun u e => mi e = u ∨ pl e = u
  have hne : ∀ e, mi e ≠ pl e := fun e => ((hadj _ _).2 ⟨e, .inl ⟨rfl, rfl⟩⟩).ne
  have hinc : ∀ {u e} (g : G), inc u e → inc (g • u) (g • e) := fun g h => by
    rcases h with rfl | rfl
    exacts [.inl (hmi g _), .inr (hpl g _)]
  have hends₂ : ∀ {u v x e}, u ≠ v → inc u e → inc v e → inc x e → x = u ∨ x = v := by
    intro u v x e huv hu hv hx
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hx with rfl | rfl <;> simp_all
  -- a vertex with a plane has no two edges only
  have hnotwo : ∀ {u a b}, inc u a → inc u b → a ≠ b →
      (∀ e, inc u e → e = a ∨ e = b) → ¬ HasPlane G u := by
    rintro u a b ha hb hab honly ⟨φ, hφ, hfix⟩
    obtain ⟨g, rfl⟩ := horb e₀ a
    refine hno ⟨(MulAut.conj g⁻¹).toMonoidHom.comp (φ.comp (powMonoidHom 2)), ?_, fun x => ?_⟩
    · intro x y hxy
      have h := congrArg Multiplicative.toAdd (hφ ((MulAut.conj g⁻¹).injective hxy))
      simp only [powMonoidHom_apply, toAdd_pow] at h
      exact Multiplicative.toAdd.injective (nsmul_right_injective two_ne_zero h)
    · have hmem : ∀ e, inc u e → φ x • e = g • e₀ ∨ φ x • e = b := fun e he =>
        honly _ (hfix x ▸ hinc (φ x) he)
      have hsq : φ x • φ x • g • e₀ = g • e₀ := by
        rcases hmem _ ha with h | h
        · rw [h, h]
        · rw [h]
          exact (hmem _ hb).resolve_right fun h' => hab (MulAction.injective _ (h.trans h'.symm))
      show (g⁻¹ * φ (x ^ 2) * g⁻¹⁻¹) • e₀ = e₀
      rw [map_pow, pow_two, inv_inv, mul_smul, mul_smul, mul_smul, hsq, inv_smul_smul]
  -- each edge has an end with a plane
  have hplane : ∀ (g : G) {v : V}, HasPlane G v → HasPlane G (g • v) := fun g v ⟨φ, hφ, hfix⟩ =>
    ⟨(MulAut.conj g).toMonoidHom.comp φ, (MulAut.conj g).injective.comp hφ, fun x => by
      show (g * φ x * g⁻¹) • g • v = g • v
      rw [mul_smul, mul_smul, inv_smul_smul, hfix]⟩
  obtain ⟨eP, heP⟩ : ∃ e, inc v₀ e := by
    have : Nontrivial V := ⟨_, _, hne e₀⟩
    obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v₀
    obtain ⟨e, he⟩ := (hadj _ _).1 hw
    exact ⟨e, he.imp And.left And.right⟩
  have hend : ∀ e, ∃ v, inc v e ∧ HasPlane G v := fun e => by
    obtain ⟨g, rfl⟩ := horb eP e
    exact ⟨_, hinc g heP, hplane g hv₀⟩
  have huniq : ∀ {x y e}, inc x e → inc y e → ¬ HasPlane G x → ¬ HasPlane G y → x = y := by
    intro x y e hx hy hxP hyP
    obtain ⟨v, hv, hvP⟩ := hend e
    by_contra hxy
    rcases hends₂ hxy hx hy hv with rfl | rfl
    exacts [hxP hvP, hyP hvP]
  -- the subgroup fixes the geodesic between the edge and its translate
  have hfix₀ : ∀ k ∈ K, k • e₀ = e₀ := fun k hk => hK hk
  have hfix₁ : ∀ k ∈ K, k • c • e₀ = c • e₀ := fun k hk => by
    rw [← mul_smul, ← (hc k hk).eq, mul_smul, hfix₀ k hk]
  have hrel : ∀ {a b : E}, (∀ k ∈ K, k • a = a) → (∀ k ∈ K, k • b = b) →
      stabilizer G b = stabilizer G e₀ →
      (stabilizer G a ⊓ stabilizer G b).relIndex (stabilizer G b) ≠ 0 := fun ha hb hbe h =>
    hKi (hbe ▸ Subgroup.relIndex_eq_zero_of_le_left
      (le_inf (fun k hk => ha k hk) fun k hk => hb k hk) h)
  obtain ⟨r, u, hr, hu, hle⟩ : ∃ r u, inc r e₀ ∧ inc u (c • e₀) ∧
      ∀ {x y}, inc x e₀ → inc y (c • e₀) → T.dist r u ≤ T.dist x y := by
    let ends : E → Bool → V := fun e b => if b then pl e else mi e
    have hincEnds : ∀ e b, inc (ends e b) e := fun e b => by cases b <;> simp [inc, ends]
    have hsurj : ∀ {x e}, inc x e → ∃ b, ends e b = x := fun {x e} h =>
      h.elim (fun h => ⟨false, h⟩) fun h => ⟨true, h⟩
    obtain ⟨⟨i, j⟩, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × Bool))
      (fun p => T.dist (ends e₀ p.1) (ends (c • e₀) p.2)) Finset.univ_nonempty
    refine ⟨ends e₀ i, ends (c • e₀) j, hincEnds _ _, hincEnds _ _, fun {x y} hx hy => ?_⟩
    obtain ⟨i', rfl⟩ := hsurj hx
    obtain ⟨j', rfl⟩ := hsurj hy
    exact hmin (i', j') (Finset.mem_univ _)
  have hfixEnd : ∀ {x e}, inc x e → ∀ g : G, g • e = e → g • x = x := by
    rintro x e (rfl | rfl) g hg <;> [rw [← hmi, hg]; rw [← hpl, hg]]
  let φ : G → (T →g T) := fun g => ⟨(g • ·), fun {u v} h => by
    obtain ⟨e, he⟩ := (hadj u v).1 h
    exact (hadj _ _).2 ⟨g • e, by simpa [hmi, hpl] using he⟩⟩
  obtain ⟨p, hp, hlen⟩ := hT.connected.exists_path_of_dist r u
  have hpfix : ∀ k ∈ K, ∀ z ∈ p.support, k • z = z := fun k hk z hz => by
    have h0 : φ k r = r := hfixEnd hr k (hfix₀ k hk)
    have h1 : φ k u = u := hfixEnd hu k (hfix₁ k hk)
    have hq : ((p.map (φ k)).copy h0 h1).IsPath := (SimpleGraph.Walk.isPath_copy _ _ _).2
      (hp.map (MulAction.injective k))
    have heq : (p.map (φ k)).copy h0 h1 = p :=
      congrArg Subtype.val ((hT.isAcyclic.subsingleton_path _ _).elim ⟨_, hq⟩ ⟨p, hp⟩)
    obtain ⟨n, rfl, -⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.1 hz
    conv_rhs => rw [← heq, SimpleGraph.Walk.getVert_copy, SimpleGraph.Walk.getVert_map]
    rfl
  have hedge : ∀ {x y}, T.Adj x y → x ∈ p.support → y ∈ p.support →
      ∃ e, inc x e ∧ inc y e ∧ ∀ k ∈ K, k • e = e := fun {x y} hxy hx hy => by
    obtain ⟨e, he⟩ := (hadj x y).1 hxy
    refine ⟨e, he.imp And.left And.right, (he.symm.imp And.left And.right),
      fun k hk => hends _ _ ?_ ?_⟩
    · rw [hmi]
      rcases he with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> [exact hpfix k hk x hx; exact hpfix k hk y hy]
    · rw [hpl]
      rcases he with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> [exact hpfix k hk y hy; exact hpfix k hk x hx]
  -- two edges at the first vertex fixed by the subgroup are swapped by the group
  have hswap : ∀ {g : G}, inc r (g • e₀) → g • e₀ ≠ e₀ → (∀ k ∈ K, k • g • e₀ = g • e₀) →
      ¬ HasPlane G r ∧ g • g • e₀ = e₀ ∧ stabilizer G (g • e₀) = stabilizer G e₀ := by
    intro g hrg hg hgK
    have honly := hval r (g • e₀) e₀ hrg hr hg (hrel hgK hfix₀ rfl)
    have hrP := hnotwo hrg hr hg honly
    have hgr : g • r = r := huniq (hinc g hr) hrg
      (fun h => hrP (by simpa using hplane g⁻¹ h)) hrP
    have hgg : g • g • e₀ = e₀ := (honly _ (hgr ▸ hinc g hrg)).resolve_left
      fun h => hg (MulAction.injective g h)
    refine ⟨hrP, hgg, Subgroup.ext fun k => ⟨fun hk => ?_, fun hk => ?_⟩⟩
    · exact (honly _ (hfixEnd hrg k hk ▸ hinc k hr)).resolve_left fun h =>
        hg (MulAction.injective k ((show k • g • e₀ = g • e₀ from hk).trans h.symm))
    · exact (honly _ (hfixEnd hr k hk ▸ hinc k hrg)).resolve_right fun h =>
        hg (MulAction.injective k (h.trans (show k • e₀ = e₀ from hk).symm))
  cases p with
  | nil => exact h2 (hswap hu h1 hfix₁).2.1
  | @cons _ s _ hrs q =>
    obtain ⟨f, hrf, hsf, hfK⟩ := hedge hrs (by simp) (by simp)
    have hlt : q.length < T.dist r u := by simp [← hlen]
    have hfe : f ≠ e₀ := by
      rintro rfl
      exact ((hle hsf hu).trans (SimpleGraph.dist_le q)).not_gt hlt
    obtain ⟨g, rfl⟩ := horb e₀ f
    obtain ⟨hrP, -, hst⟩ := hswap hrf hfe hfK
    obtain ⟨v, hv, hvP⟩ := hend (g • e₀)
    have hsP : HasPlane G s := by
      rcases hends₂ hrs.ne hrf hsf hv with rfl | rfl
      exacts [absurd hvP hrP, hvP]
    obtain ⟨f', hsf', hf'K, hf'⟩ : ∃ f', inc s f' ∧ (∀ k ∈ K, k • f' = f') ∧ f' ≠ g • e₀ := by
      cases q with
      | nil =>
        refine ⟨c • e₀, hu, hfix₁, fun h => ?_⟩
        have h0 := hle hr (show inc r (c • e₀) from h ▸ hrf)
        simp only [SimpleGraph.dist_self, Nat.le_zero] at h0
        simp [h0] at hlen
      | @cons _ t _ hst' q' =>
        obtain ⟨f', hs', ht', hK'⟩ := hedge hst' (by simp) (by simp)
        refine ⟨f', hs', hK', ?_⟩
        rintro rfl
        rcases hends₂ hrs.ne hrf hsf ht' with rfl | rfl
        · simp [SimpleGraph.Walk.cons_isPath_iff] at hp
        · exact hst'.ne rfl
    exact hnotwo hsf' hsf hf' (hval s f' (g • e₀) hsf' hsf hf' (hrel hf'K hfK hst)) hsP

end TorusTheorem
