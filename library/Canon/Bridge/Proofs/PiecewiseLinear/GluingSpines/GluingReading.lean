/-
The gluing read from a triangulated spine.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.GluingSpines.TripleLines

/-!
# The gluing of a spine

The triple line that starts from a node towards one of its branch vertices ends at a node, coming
from a branch vertex there, and it carries each wing at its start to one at its end.  So the nodes,
with the four branch vertices at each numbered, make a gluing read from the spine, and this is
the only one with that numbering.

## Main results

* `Canon.GluingSpines.exists_isReading`: a gluing is read from a triangulated spine.
* `Canon.GluingSpines.IsReading.unique`: it is determined by the numbering.
-/

noncomputable section

open Set Geometry

namespace Canon.GluingSpines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {L : SimplicialComplex ℝ E} (hL : IsSpineComplex L) {σ : Type}

section Numbered

variable {η : σ → E} {germ : σ → Fin 4 → E} (hη : BijOn η univ (nodes hL.finite))
  (hg : ∀ t, BijOn (germ t) univ (branchVertices (linkEdges hL.finite (η t)) : Set E))
include hη hg

/-- At a numbered node the four directions are singular edges. -/
theorem isSingularEdge_of_numbering (t : σ) (a : Fin 4) :
    IsSingularEdge hL.finite {η t, germ t a} :=
  ((mem_branchVertices_iff hL (hη.mapsTo (mem_univ t)).1).1
    (Finset.mem_coe.1 ((hg t).mapsTo (mem_univ a)))).2

/-- At a numbered node each wing towards a face leads to one of the other three. -/
theorem existsUnique_label (t : σ) (a : Fin 4) {τ : Finset E}
    (hτ : τ ∈ trianglesAt hL.finite {η t, germ t a}) :
    ∃! b, b ≠ a ∧ IsWingAt hL.finite η germ t a b τ := by
  classical
  obtain ⟨hq, h4⟩ := hη.mapsTo (mem_univ t)
  obtain ⟨n, hn⟩ := hL.link _ hq
  obtain rfl : n = 4 := hn.card_branch.symm.trans h4
  have ha := Finset.mem_coe.1 ((hg t).mapsTo (mem_univ a))
  obtain ⟨other, hbij, hends⟩ := hn.arcEnds_at rfl ha
  obtain ⟨hτL, hτ3, hsub⟩ := (mem_trianglesAt_iff hL.finite).1 hτ
  have hf : τ.erase (η t) ∈ (linkEdges hL.finite (η t)).filter (germ t a ∈ ·) :=
    Finset.mem_filter.2 ⟨erase_mem_linkEdges hL.finite hτL hτ3 (hsub (by simp)),
      Finset.mem_erase.2 ⟨((mem_branchVertices_iff hL hq).1 ha).1, hsub (by simp)⟩⟩
  have hmem := Finset.mem_erase.1 (Finset.mem_coe.1 (hbij.mapsTo (Finset.mem_coe.2 hf)))
  obtain ⟨b, -, hb⟩ := (hg t).surjOn (Finset.mem_coe.2 hmem.2)
  have hba : b ≠ a := fun e ↦ hmem.1 (by rw [← hb, e])
  refine ⟨b, ⟨hba, hτ, by rw [hends _ hf, hb]⟩, fun b' ⟨hb', _, he⟩ ↦ ?_⟩
  rw [hends _ hf, ← hb] at he
  have : germ t b' ∈ ({germ t a, germ t b} : Set E) := he.symm ▸ Or.inr rfl
  rcases this with h | h
  · exact absurd ((hg t).injOn (mem_univ _) (mem_univ _) h) hb'
  · exact (hg t).injOn (mem_univ _) (mem_univ _) h

/-- Between two faces at a numbered node there is exactly one wing. -/
theorem existsUnique_isWingAt (t : σ) {a b : Fin 4} (hab : a ≠ b) :
    ∃! τ, IsWingAt hL.finite η germ t a b τ := by
  classical
  obtain ⟨hq, h4⟩ := hη.mapsTo (mem_univ t)
  obtain ⟨n, hn⟩ := hL.link _ hq
  obtain rfl : n = 4 := hn.card_branch.symm.trans h4
  have ha := Finset.mem_coe.1 ((hg t).mapsTo (mem_univ a))
  obtain ⟨other, hbij, hends⟩ := hn.arcEnds_at rfl ha
  have hne : η t ≠ germ t a := (isSingularEdge_of_numbering hL hη hg t a).ne
  obtain ⟨f, hf, hfb⟩ := hbij.surjOn (Finset.mem_coe.2 (Finset.mem_erase.2
    ⟨fun e ↦ hab ((hg t).injOn (mem_univ a) (mem_univ b) e.symm),
      Finset.mem_coe.1 ((hg t).mapsTo (mem_univ b))⟩))
  obtain ⟨hfΓ, haf⟩ := Finset.mem_filter.1 hf
  obtain ⟨s, hs, hs3, hqs, rfl⟩ := (mem_linkEdges_iff hL.finite).1 hfΓ
  refine ⟨s, ⟨(mem_trianglesAt_iff hL.finite).2 ⟨hs, hs3,
    by simp [Finset.insert_subset_iff, hqs, Finset.mem_of_mem_erase haf]⟩,
    by rw [hends _ hf, hfb]⟩, fun τ ⟨hτ, he⟩ ↦ ?_⟩
  obtain ⟨hτL, hτ3, hsub⟩ := (mem_trianglesAt_iff hL.finite).1 hτ
  have hτf : τ.erase (η t) ∈ (linkEdges hL.finite (η t)).filter (germ t a ∈ ·) :=
    Finset.mem_filter.2 ⟨erase_mem_linkEdges hL.finite hτL hτ3 (hsub (by simp)),
      Finset.mem_erase.2 ⟨hne.symm, hsub (by simp)⟩⟩
  have hmem := Finset.mem_erase.1 (Finset.mem_coe.1 (hbij.mapsTo (Finset.mem_coe.2 hτf)))
  rw [hends _ hτf] at he
  have hother : other (τ.erase (η t)) = germ t b := by
    have : other (τ.erase (η t)) ∈ ({germ t a, germ t b} : Set E) := he ▸ Or.inr rfl
    exact this.resolve_left hmem.1
  have := hbij.injOn (Finset.mem_coe.2 hτf) (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hfΓ, haf⟩))
    (hother.trans hfb.symm)
  rw [← Finset.insert_erase (hsub (Finset.mem_insert_self (η t) _)), this,
    Finset.insert_erase hqs]

end Numbered

/-- Two gluings read from a spine with one numbering are equal. -/
theorem IsReading.unique {g g' : TetrahedralGluing σ} {η : σ → E} {germ : σ → Fin 4 → E}
    (h : IsReading hL.finite g η germ) (h' : IsReading hL.finite g' η germ) : g = g' := by
  have hη := h.node_bijOn
  have hg := h.germ_bijOn
  have hp : g.partner = g'.partner := by
    funext ⟨t, a⟩
    obtain ⟨b, hab⟩ := exists_ne a
    obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hL hη hg t hab.symm
    obtain ⟨k, v, hv, h0, h1⟩ := exists_tripleLine hL (hη.mapsTo (mem_univ t))
      (isSingularEdge_of_numbering hL hη hg t a)
    have key : ∀ g₁ : TetrahedralGluing σ, IsReading hL.finite g₁ η germ →
        η (g₁.partner (t, a)).1 = v k ∧
          germ (g₁.partner (t, a)).1 (g₁.partner (t, a)).2 = v (k - 1) := by
      intro g₁ h₁
      obtain ⟨τ', -, hl⟩ := h₁.wing t a b hab.symm τ hτ
      rw [← h0, ← h1] at hl
      rcases hv.eq_or_last hL (by rw [h0, h1]; exact hτ.1) (hη.mapsTo (mem_univ _))
          (Finset.mem_insert_self _ _) hl with ⟨hd, -, hq⟩ | ⟨hd, hq⟩
      · rw [h0] at hq
        have ht := hη.injOn (mem_univ _) (mem_univ _) hq
        rw [h0, h1, ht] at hd
        exact absurd (Prod.ext ht ((hg t).injOn (mem_univ _) (mem_univ _) (eq_of_pair_eq hd)))
          (g₁.partner_ne (t, a))
      · rw [hq, Finset.pair_comm (v (k - 1))] at hd
        exact ⟨hq, eq_of_pair_eq hd⟩
    have ht := hη.injOn (mem_univ _) (mem_univ _) ((key g h).1.trans (key g' h').1.symm)
    refine Prod.ext ht ((hg _).injOn (mem_univ _) (mem_univ _) ((key g h).2.trans ?_))
    rw [ht, (key g' h').2]
  have hm : g.vertexMap = g'.vertexMap := by
    funext ⟨t, a⟩
    refine Equiv.ext fun b ↦ ?_
    rcases eq_or_ne b a with rfl | hba
    · exact (g.vertexMap_self (t, b)).trans ((congrArg Prod.snd (congrFun hp (t, b))).trans
        (g'.vertexMap_self (t, b)).symm)
    obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hL hη hg t hba.symm
    obtain ⟨τ₁, hτ₁, hl₁⟩ := h.wing t a b hba.symm τ hτ
    obtain ⟨τ₂, hτ₂, hl₂⟩ := h'.wing t a b hba.symm τ hτ
    rw [← hp] at hτ₂ hl₂
    obtain ⟨k, v, hv, h0, h1⟩ := exists_tripleLine hL (hη.mapsTo (mem_univ t))
      (isSingularEdge_of_numbering hL hη hg t a)
    rw [← h0, ← h1] at hl₁ hl₂
    obtain rfl := hv.eq_of_linked hL (by rw [h0, h1]; exact hτ.1) hl₁ hl₂
    have hne : ∀ g₁ : TetrahedralGluing σ, g₁.partner = g.partner →
        g₁.vertexMap (t, a) b ≠ (g.partner (t, a)).2 := fun g₁ hg₁ e ↦ hba <| by
      rw [← congrFun hg₁ (t, a), ← g₁.vertexMap_self (t, a)] at e
      exact (g₁.vertexMap (t, a)).injective e
    exact (existsUnique_label hL hη hg _ _ hτ₁.1).unique ⟨hne g rfl, hτ₁⟩
      ⟨hne g' hp.symm, hτ₂⟩
  cases g
  cases g'
  simp only at hp hm
  subst hp hm
  rfl

/-- A gluing is read from a triangulated spine. -/
theorem exists_isReading : ∃ (n : ℕ) (g : TetrahedralGluing (Fin n)) (η : Fin n → E)
    (germ : Fin n → Fin 4 → E), IsReading hL.finite g η germ := by
  classical
  have hfin : (nodes hL.finite).Finite := by
    refine (hL.finite.preimage (f := fun q : E ↦ ({q} : Finset E))
      (Finset.singleton_injective.injOn)).subset fun q hq ↦ hq.1
  set N := hfin.toFinset
  let η : Fin N.card → E := fun i ↦ (N.equivFin.symm i).1
  have hη : BijOn η univ (nodes hL.finite) :=
    ⟨fun i _ ↦ hfin.mem_toFinset.1 (N.equivFin.symm i).2,
      fun i _ j _ e ↦ N.equivFin.symm.injective (Subtype.ext e),
      fun q hq ↦ ⟨N.equivFin ⟨q, hfin.mem_toFinset.2 hq⟩, mem_univ _, by simp [η]⟩⟩
  let B : Fin N.card → Finset E := fun t ↦ branchVertices (linkEdges hL.finite (η t))
  have hB : ∀ t, (B t).card = 4 := fun t ↦ (hη.mapsTo (mem_univ t)).2
  let germ : Fin N.card → Fin 4 → E := fun t a ↦
    ((B t).equivFinOfCardEq (hB t)).symm a
  have hg : ∀ t, BijOn (germ t) univ (branchVertices (linkEdges hL.finite (η t)) : Set E) :=
    fun t ↦ ⟨fun a _ ↦ (((B t).equivFinOfCardEq (hB t)).symm a).2,
      fun a _ b _ e ↦ ((B t).equivFinOfCardEq (hB t)).symm.injective (Subtype.ext e),
      fun x hx ↦ ⟨(B t).equivFinOfCardEq (hB t) ⟨x, hx⟩, mem_univ _, by simp [germ]⟩⟩
  -- the far end of each line
  have hline : ∀ f : Fin N.card × Fin 4, ∃ p : Fin N.card × Fin 4, ∃ k v,
      IsTripleLine hL.finite k v ∧ v 0 = η f.1 ∧ v 1 = germ f.1 f.2 ∧ v k = η p.1 ∧
        v (k - 1) = germ p.1 p.2 := by
    intro f
    obtain ⟨k, v, hv, h0, h1⟩ := exists_tripleLine hL (hη.mapsTo (mem_univ f.1))
      (isSingularEdge_of_numbering hL hη hg f.1 f.2)
    obtain ⟨t', -, ht'⟩ := hη.surjOn hv.last
    have he := hv.edge (k - 1) (by have := hv.pos; omega)
    rw [Nat.sub_add_cancel hv.pos, Finset.pair_comm] at he
    obtain ⟨a', -, ha'⟩ := (hg t').surjOn (Finset.mem_coe.2
      ((mem_branchVertices_iff hL (hη.mapsTo (mem_univ t')).1).2
        ⟨(ht'.symm ▸ he.ne).symm, ht'.symm ▸ he⟩))
    exact ⟨(t', a'), k, v, hv, h0, h1, ht'.symm, ha'.symm⟩
  choose p k v hv h0 h1 hk hk1 using hline
  have hkey : ∀ f f' : Fin N.card × Fin 4, η f'.1 = v f (k f) →
      germ f'.1 f'.2 = v f (k f - 1) →
      k f' = k f ∧ ∀ m, m ≤ k f' → v f' m = v f (k f - m) := fun f f' e0 e1 ↦
    (hv f').eq_of_start hL ((hv f).rev hL) (by rw [h0, e0]; simp) (by rw [h1, e1])
  have hinv : ∀ f, p (p f) = f := fun f ↦ by
    obtain ⟨e, hm⟩ := hkey f (p f) (hk f).symm (hk1 f).symm
    have := (hv f).pos
    have e0 : η (p (p f)).1 = η f.1 := by
      rw [← hk, hm _ le_rfl, e, Nat.sub_self, h0]
    have et := hη.injOn (mem_univ _) (mem_univ _) e0
    have e1 : germ (p (p f)).1 (p (p f)).2 = germ f.1 f.2 := by
      rw [← hk1, hm _ (by omega), e, show k f - (k f - 1) = 1 by omega, h1]
    exact Prod.ext et ((hg f.1).injOn (mem_univ _) (mem_univ _) (et ▸ e1))
  have hne : ∀ f, p f ≠ f := fun f e ↦ by
    obtain ⟨-, hm⟩ := hkey f f (by rw [hk, e]) (by rw [hk1, e])
    exact (hv f).not_rev hL hm
  -- the vertex maps
  let W : Fin N.card × Fin 4 → Fin 4 → Fin 4 → Prop := fun f b b' ↦
    b = f.2 ∧ b' = (p f).2 ∨ b ≠ f.2 ∧ b' ≠ (p f).2 ∧ ∃ τ τ',
      IsWingAt hL.finite η germ f.1 f.2 b τ ∧
      IsWingAt hL.finite η germ (p f).1 (p f).2 b' τ' ∧
      WingLinked hL.finite ({η f.1, germ f.1 f.2}, τ) ({η (p f).1, germ (p f).1 (p f).2}, τ')
  have hex : ∀ f b, ∃ b', W f b b' := by
    intro f b
    rcases eq_or_ne b f.2 with hb | hb
    · exact ⟨_, .inl ⟨hb, rfl⟩⟩
    obtain ⟨τ, hτ, -⟩ := existsUnique_isWingAt hL hη hg f.1 hb.symm
    have hτ' : τ ∈ trianglesAt hL.finite {v f 0, v f 1} := by rw [h0, h1]; exact hτ.1
    obtain ⟨T, hT0, hT, hstep⟩ := (hv f).exists_wings hL hτ'
    have hlast : T (k f - 1) ∈ trianglesAt hL.finite {η (p f).1, germ (p f).1 (p f).2} := by
      have := hT (k f - 1) (by have := (hv f).pos; omega)
      rwa [Nat.sub_add_cancel (hv f).pos, hk, hk1, Finset.pair_comm] at this
    obtain ⟨b', ⟨hb', hw⟩, -⟩ := existsUnique_label hL hη hg _ _ hlast
    refine ⟨b', .inr ⟨hb, hb', τ, _, hτ, hw, ?_⟩⟩
    have := ((hv f).wingLinked_iff hL hT hstep).2 ⟨k f - 1, by have := (hv f).pos; omega, rfl⟩
    rwa [Nat.sub_add_cancel (hv f).pos, hk, hk1, hT0, h0, h1,
      Finset.pair_comm (germ (p f).1 (p f).2)] at this
  have huniq : ∀ {f b x y}, W f b x → W f b y → x = y := by
    rintro f b x y (⟨hb, rfl⟩ | ⟨hb, hx, τ, τ₁, hτ, hw₁, hl₁⟩)
      (⟨hb', rfl⟩ | ⟨hb', hy, τ₀, τ₂, hτ₀, hw₂, hl₂⟩)
    · rfl
    · exact absurd hb hb'
    · exact absurd hb' hb
    obtain rfl := (existsUnique_isWingAt hL hη hg f.1 hb.symm).unique hτ hτ₀
    have hτ' : τ ∈ trianglesAt hL.finite {v f 0, v f 1} := by rw [h0, h1]; exact hτ.1
    rw [← h0, ← h1] at hl₁ hl₂
    obtain rfl := (hv f).eq_of_linked hL hτ' hl₁ hl₂
    exact (existsUnique_label hL hη hg _ _ hw₁.1).unique ⟨hx, hw₁⟩ ⟨hy, hw₂⟩
  have hsymm : ∀ {f b x}, W f b x → W (p f) x b := by
    intro f b x hw
    simp only [W, hinv]
    rcases hw with ⟨hb, hx⟩ | ⟨hb, hx, τ, τ', hτ, hτ', hl⟩
    · exact .inl ⟨hx, hb⟩
    · exact .inr ⟨hx, hb, τ', τ, hτ', hτ, WingLinked.symm hl⟩
  choose π hπ using hex
  have hback : ∀ f b, π (p f) (π f b) = b := fun f b ↦ huniq (hπ _ _) (hsymm (hπ f b))
  let g : TetrahedralGluing (Fin N.card) :=
    { partner := p
      vertexMap := fun f ↦ ⟨π f, π (p f), hback f, fun b ↦ by
        simpa only [hinv] using hback (p f) b⟩
      partner_partner := hinv
      partner_ne := hne
      vertexMap_self := fun f ↦ huniq (hπ f f.2) (.inl ⟨rfl, rfl⟩)
      vertexMap_partner := fun f ↦ Equiv.ext fun _ ↦ rfl }
  refine ⟨_, g, η, germ, hη, hg, fun t a b hab τ hτ ↦ ?_⟩
  rcases hπ (t, a) b with ⟨hb, -⟩ | ⟨-, -, τ₀, τ', hτ₀, hτ', hl⟩
  · exact absurd hb.symm hab
  obtain rfl := (existsUnique_isWingAt hL hη hg t hab).unique hτ hτ₀
  exact ⟨τ', hτ', hl⟩

end Canon.GluingSpines
