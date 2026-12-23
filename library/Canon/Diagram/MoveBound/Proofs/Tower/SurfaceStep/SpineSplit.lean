/-
One midpoint on the longest word of a spine.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SurfaceStep.SpineWords

/-!
# Dividing the longest word

The midpoint of the edge of the triangle to divide, with the word of the third corner, leaves the
same rule on the new triangles.

## Main results

* `LowDimensionalTopology.Tower.IsSpineWords.exists_split`: one midpoint.
-/

open Set Finset Canon Canon.TriangleSurface FreeGroup

noncomputable section

namespace LowDimensionalTopology.Tower

section State

variable {V κ : Type*} [DecidableEq V] [DecidableEq κ]

variable {S : Finset (Finset V)} {ψ : V → V → FreeGroup κ} {I : Finset κ} {V₀ : Finset V}
  {wd : V → V → List (κ × Bool)} {free : Finset V → Finset V} {rank : Finset V → ℕ} {a b c p : V}
  {s : Finset V}

/-- The free edges and ranks of the new triangles. -/
theorem IsSpineWords.exists_split_free (h : IsSpineWords S ψ I V₀ wd free rank)
    (hsp : IsSplittable S a b p) (hs : s ∈ S) (hca : c ≠ a) (hcb : c ≠ b) (hseq : s = {a, b, c})
    (hw : wd a b = wd a c ++ wd c b) (hfree : free s = {a, b})
    (hor : ∀ t ∈ S, t ≠ s → {a, b} ⊆ t → ∃ d, d ≠ a ∧ d ≠ b ∧ d ∉ s ∧ t = {a, b, d} ∧
      free t = {a, d} ∧ wd a d = wd a b ++ wd b d ∧ rank t < rank s)
    {wd' : V → V → List (κ × Bool)} (hdiag : ∀ x, wd' x x = [])
    (hsymm : ∀ x y, wd' y x = invRev (wd' x y))
    (hwold : ∀ x y, x ≠ p → y ≠ p → wd' x y = wd x y)
    (hwnew : ∀ x, x ≠ p → wd' p x = if x ∈ s then wd c x else wd c b ++ wd b x) :
    ∃ free' : Finset V → Finset V, ∃ rank' : Finset V → ℕ,
      (∀ u ∈ splitEdge S a b p, ∃ x y z, u = {x, y, z} ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        free' u = {x, y} ∧ wd' x y = wd' x z ++ wd' z y) ∧
      (∀ u ∈ splitEdge S a b p, ∀ v ∈ splitEdge S a b p, v ≠ u → free' u ⊆ v →
        rank' v < rank' u) ∧
      ∀ e ∈ edges (splitEdge S a b p), ∀ x ∈ e, ∀ y ∈ e, 2 ≤ (wd' x y).length →
        ∃ u ∈ splitEdge S a b p, free' u = e := by
  classical
  have hab := hsp.ne
  obtain ⟨hpa, hpb⟩ := hsp.ne_ends
  have hpS : ∀ {t}, t ∈ S → p ∉ t := fun ht => hsp.notMem_of_mem ht
  have hpc : p ≠ c := fun e => hpS hs (by rw [hseq, e]; simp)
  have has : a ∈ s := hseq ▸ by simp
  have hbs : b ∈ s := hseq ▸ by simp
  have hcs : c ∈ s := hseq ▸ by simp
  set free' : Finset V → Finset V := fun u => if p ∈ u then
    (if c ∈ u then u.erase c else if a ∈ u then u.erase p else u.erase b) else free u with hfree'
  set rank' : Finset V → ℕ := fun u => if p ∈ u then
    (if c ∈ u then 3 * rank s else if a ∈ u then 3 * rank (insert a (insert b (u.erase p)))
      else 3 * rank (insert a (insert b (u.erase p))) + 1) else 3 * rank u with hrank'
  set f : V → List (κ × Bool) := fun x => if x ∈ s then wd c x else wd c b ++ wd b x with hfdef
  have hfs : ∀ x ∈ s, f x = wd c x := fun x hx => if_pos hx
  replace hwnew : ∀ x, x ≠ p → wd' p x = f x := hwnew
  -- the new triangles
  have hcases : ∀ u ∈ splitEdge S a b p, (u ∈ S ∧ ¬(a ∈ u ∧ b ∈ u)) ∨ u = {p, b, c} ∨
      u = {p, a, c} ∨ ∃ t d, t ∈ S ∧ t ≠ s ∧ t = {a, b, d} ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧ d ≠ p ∧
        d ∉ s ∧ free t = {a, d} ∧ wd a d = wd a b ++ wd b d ∧ rank t < rank s ∧
        (u = {p, b, d} ∨ u = {p, a, d}) := by
    intro u hu
    obtain ⟨t, ht, ⟨hn, rfl⟩ | ⟨hat, hbt, hu'⟩⟩ := mem_splitEdge.1 hu
    · exact .inl ⟨ht, hn⟩
    by_cases hts : t = s
    · subst hts
      obtain ⟨c', hca', hcb', -, he, e1, e2⟩ := hsp.exists_eq ht hat hbt
      obtain rfl : c = c' := by
        have : c ∈ ({a, b, c'} : Finset V) := he ▸ hcs
        simpa [hca, hcb] using this
      rw [e1, e2] at hu'
      exact hu'.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl h))
    obtain ⟨d, hda, hdb, hds, he, h1, h2, h3⟩ :=
      hor t ht hts (by simp [Finset.insert_subset_iff, hat, hbt])
    have hdp : d ≠ p := fun e => hpS ht (by rw [he, e]; simp)
    refine .inr (.inr (.inr ⟨t, d, ht, hts, he, hda, hdb, fun e => hds (e ▸ hcs), hdp, hds, h1,
      h2, h3, ?_⟩))
    obtain ⟨d', -, -, -, he', e1, e2⟩ := hsp.exists_eq ht hat hbt
    obtain rfl : d = d' := by
      have : d ∈ ({a, b, d'} : Finset V) := he' ▸ (he ▸ by simp)
      simpa [hda, hdb] using this
    rwa [e1, e2] at hu'
  have hS₁ : free' {p, b, c} = {p, b} ∧ rank' {p, b, c} = 3 * rank s := by
    simp only [hfree', hrank', Finset.mem_insert, true_or, if_true, Finset.mem_singleton,
      or_true]
    exact ⟨by ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind,
      trivial⟩
  have hS₂ : free' {p, a, c} = {p, a} ∧ rank' {p, a, c} = 3 * rank s := by
    simp only [hfree', hrank', Finset.mem_insert, true_or, if_true, Finset.mem_singleton,
      or_true]
    exact ⟨by ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind,
      trivial⟩
  have hT₁ : ∀ d, d ≠ a → d ≠ b → d ≠ c → d ≠ p →
      free' {p, a, d} = {a, d} ∧ rank' {p, a, d} = 3 * rank {a, b, d} ∧
        free' {p, b, d} = {p, d} ∧ rank' {p, b, d} = 3 * rank {a, b, d} + 1 := by
    intro d hda hdb hdc hdp
    have e1 : insert a (insert b (({p, a, d} : Finset V).erase p)) = {a, b, d} := by
      ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    have e2 : insert a (insert b (({p, b, d} : Finset V).erase p)) = {a, b, d} := by
      ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind
    have hc₁ : c ∉ ({p, a, d} : Finset V) := by simp [hpc.symm, hca, hdc.symm]
    have hc₂ : c ∉ ({p, b, d} : Finset V) := by simp [hpc.symm, hcb, hdc.symm]
    have ha₁ : a ∈ ({p, a, d} : Finset V) := by simp
    have ha₂ : a ∉ ({p, b, d} : Finset V) := by simp [hpa.symm, hab, hda.symm]
    simp only [hfree', hrank', Finset.mem_insert_self, if_true, if_neg hc₁, if_neg hc₂,
      if_pos ha₁, if_neg ha₂, e1, e2]
    refine ⟨?_, trivial, ?_, trivial⟩ <;>
      (ext v; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]; grind)
  have hold' : ∀ {u}, u ∈ S → free' u = free u ∧ rank' u = 3 * rank u := fun hu => by
    simp [hfree', hrank', hpS hu]
  have hpar : ∀ v ∈ splitEdge S a b p, ∃ v₀ ∈ S, v ⊆ insert p v₀ ∧ rank' v ≤ 3 * rank v₀ + 1 ∧
      (p ∉ v → v = v₀) ∧ (v₀ = s → p ∈ v → v = {p, b, c} ∨ v = {p, a, c}) ∧
      (p ∈ v → a ∈ v₀ ∧ b ∈ v₀) := by
    intro v hv
    rcases hcases v hv with ⟨hv, hn⟩ | rfl | rfl | ⟨t, d, ht, hts, he, hda, hdb, hdc, hdp, -, -,
      -, -, hv'⟩
    · exact ⟨v, hv, Finset.subset_insert _ _, by rw [(hold' hv).2]; omega, fun _ => rfl,
        fun _ hp => absurd hp (hpS hv), fun hp => absurd hp (hpS hv)⟩
    · exact ⟨s, hs, by simp [Finset.insert_subset_iff, hbs, hcs], by omega,
        fun hp => absurd (by simp) hp, fun _ _ => .inl rfl, fun _ => ⟨has, hbs⟩⟩
    · exact ⟨s, hs, by simp [Finset.insert_subset_iff, has, hcs], by omega,
        fun hp => absurd (by simp) hp, fun _ _ => .inr rfl, fun _ => ⟨has, hbs⟩⟩
    · have := hT₁ d hda hdb hdc hdp
      rcases hv' with rfl | rfl <;>
        exact ⟨t, ht, by subst he; simp [Finset.insert_subset_iff], by subst he; omega,
          fun hp => absurd (by simp) hp, fun e => absurd e hts, fun _ => by simp [he]⟩
  have hfsub : ∀ {u}, u ∈ S → free u ⊆ u := fun {u} hu => by
    obtain ⟨x, y, z, he, -, -, -, hf, -⟩ := h.free_spec u hu
    rw [hf, he]
    simp [Finset.insert_subset_iff]
  refine ⟨free', rank', ?_, ?_, ?_⟩
  · -- free edges
    intro u hu
    rcases hcases u hu with ⟨hu, -⟩ | rfl | rfl | ⟨t, d, ht, hts, he, hda, hdb, hdc, hdp, hds, -,
      hwad, -, hu'⟩
    · obtain ⟨x, y, z, he, hxy, hxz, hyz, hf, hxw⟩ := h.free_spec u hu
      have hne : ∀ v ∈ u, v ≠ p := fun v hv e => hpS hu (e ▸ hv)
      have hx := hne x (he ▸ by simp)
      have hy := hne y (he ▸ by simp)
      have hz := hne z (he ▸ by simp)
      exact ⟨x, y, z, he, hxy, hxz, hyz, (hold' hu).1.trans hf,
        by rw [hwold x y hx hy, hwold x z hx hz, hwold z y hz hy, hxw]⟩
    · exact ⟨p, b, c, rfl, hpb, hpc, hcb.symm, hS₁.1, by
        rw [hwnew b hpb.symm, hwnew c hpc.symm, hwold c b hpc.symm hpb.symm, hfs b hbs, hfs c hcs,
          h.diag, List.nil_append]⟩
    · exact ⟨p, a, c, rfl, hpa, hpc, hca.symm, hS₂.1, by
        rw [hwnew a hpa.symm, hwnew c hpc.symm, hwold c a hpc.symm hpa.symm, hfs a has, hfs c hcs,
          h.diag, List.nil_append]⟩
    · obtain ⟨f₁, -, f₂, -⟩ := hT₁ d hda hdb hdc hdp
      have hfd : f d = wd c b ++ wd b d := if_neg hds
      rcases hu' with rfl | rfl
      · exact ⟨p, d, b, by rw [Finset.pair_comm b d], hdp.symm, hpb, hdb, f₂, by
          rw [hwnew d hdp, hwnew b hpb.symm, hwold b d hpb.symm hdp, hfs b hbs, hfd]⟩
      · exact ⟨a, d, p, by ext v; simp; tauto, hda.symm, hpa.symm, hdp,
          f₁, by
          rw [hwold a d hpa.symm hdp, hsymm p a, hwnew d hdp, hwnew a hpa.symm, hfs a has, hfd,
            ← h.symm, ← List.append_assoc, ← hw, hwad]⟩
  · -- ranks
    intro u hu v hv hvu hsub
    obtain ⟨v₀, hv₀, hvsub, hvle, hvold, hvs, hvab⟩ := hpar v hv
    -- an old free edge in a piece
    have key : ∀ {w}, w ∈ S → v₀ ≠ w → free w ⊆ v → 3 * rank v₀ + 1 < 3 * rank w :=
      fun {w} hw hne hsub => by
      have := h.rank_lt w hw v₀ hv₀ hne fun x hx =>
        (Finset.mem_insert.1 (hvsub (hsub hx))).resolve_left fun e => hpS hw (e ▸ hfsub hw hx)
      omega
    have hlow : v₀ ≠ s → p ∈ v → 3 * rank v₀ + 1 < 3 * rank s := fun hne hp => by
      have := h.rank_lt s hs v₀ hv₀ hne
        (by simp [hfree, Finset.insert_subset_iff, hvab hp])
      omega
    rcases hcases u hu with ⟨hu₀, hn⟩ | rfl | rfl | ⟨t, d, ht, hts, rfl, hda, hdb, hdc, hdp, hds,
      hft, -, hlt, hu'⟩
    · rw [(hold' hu₀).1] at hsub
      rw [(hold' hu₀).2]
      by_cases hne : v₀ = u
      · subst hne
        by_cases hpv : p ∈ v
        · exact absurd (hvab hpv) hn
        · exact absurd (hvold hpv) hvu
      · have := key hu₀ hne hsub
        omega
    · rw [hS₁.1] at hsub
      have hpv : p ∈ v := hsub (by simp)
      have hbv : b ∈ v := hsub (by simp)
      rw [hS₁.2]
      by_cases hne : v₀ = s
      · rcases hvs hne hpv with rfl | rfl
        · exact absurd rfl hvu
        · simp [hpb.symm, hab.symm, hcb.symm] at hbv
      · have := hlow hne hpv
        omega
    · rw [hS₂.1] at hsub
      have hpv : p ∈ v := hsub (by simp)
      have hav : a ∈ v := hsub (by simp)
      rw [hS₂.2]
      by_cases hne : v₀ = s
      · rcases hvs hne hpv with rfl | rfl
        · simp [hpa.symm, hab, hca.symm] at hav
        · exact absurd rfl hvu
      · have := hlow hne hpv
        omega
    · obtain ⟨f₁, r₁, f₂, r₂⟩ := hT₁ d hda hdb hdc hdp
      rcases hu' with rfl | rfl
      · rw [f₂] at hsub
        have hpv : p ∈ v := hsub (by simp)
        have hdv : d ∈ v := hsub (by simp)
        rcases hcases v hv with ⟨hv', -⟩ | rfl | rfl | ⟨t', d', -, -, -, hda', hdb', hdc', hdp', -,
          -, -, -, hv'⟩
        · exact absurd hpv (hpS hv')
        · simp [hdp, hdb, hdc] at hdv
        · simp [hdp, hda, hdc] at hdv
        · rcases hv' with rfl | rfl
          · obtain rfl : d = d' := by simpa [hdp, hdb] using hdv
            exact absurd rfl hvu
          · obtain rfl : d = d' := by simpa [hdp, hda] using hdv
            omega
      · rw [f₁] at hsub
        rw [r₁]
        by_cases hne : v₀ = {a, b, d}
        · exfalso
          have hdv : d ∈ v := hsub (by simp)
          have hav : a ∈ v := hsub (by simp)
          by_cases hpv : p ∈ v
          · rcases hcases v hv with ⟨hv', -⟩ | rfl | rfl | ⟨t', d', -, -, -, hda', hdb', hdc',
              hdp', -, -, -, -, hv'⟩
            · exact hpS hv' hpv
            · simp [hdp, hdb, hdc] at hdv
            · simp [hdp, hda, hdc] at hdv
            · rcases hv' with rfl | rfl
              · simp [hpa.symm, hab, hda'.symm] at hav
              · obtain rfl : d = d' := by simpa [hdp, hda] using hdv
                exact hvu rfl
          · rcases hcases v hv with ⟨-, hn⟩ | rfl | rfl | ⟨t', d', -, -, -, -, -, -, -, -, -, -, -,
              hv'⟩
            · exact hn (by rw [hvold hpv, hne]; simp)
            · simp at hpv
            · simp at hpv
            · rcases hv' with rfl | rfl <;> simp at hpv
        · have := key ht hne (hft ▸ hsub)
          omega
  · -- the long edges are free
    have hm₁ : ({p, b, c} : Finset V) ∈ splitEdge S a b p ∧
        ({p, a, c} : Finset V) ∈ splitEdge S a b p := by
      obtain ⟨c', -, -, -, he, e1, e2⟩ := hsp.exists_eq hs has hbs
      obtain rfl : c = c' := by
        have : c ∈ ({a, b, c'} : Finset V) := he ▸ hcs
        simpa [hca, hcb] using this
      exact ⟨mem_splitEdge.2 ⟨s, hs, .inr ⟨has, hbs, .inl e1.symm⟩⟩,
        mem_splitEdge.2 ⟨s, hs, .inr ⟨has, hbs, .inr e2.symm⟩⟩⟩
    have hedge : ∀ e ∈ edges (splitEdge S a b p),
        (e ∈ (edges S).erase {a, b} ∧ ∀ x ∈ e, x ≠ p) ∨
          ∃ v, v ≠ p ∧ e = {p, v} ∧ ∃ t ∈ S, a ∈ t ∧ b ∈ t ∧ v ∈ t := by
      intro e he
      rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at he
      rcases he with he | ⟨v, hv, rfl⟩
      · obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_of_mem_erase he)
        exact .inl ⟨he, fun x hx e => hpS ht (e ▸ het hx)⟩
      · obtain ⟨t, ht, hat, hbt, hvt⟩ := IsSplittable.mem_corners.1 hv
        exact .inr ⟨v, fun e => hpS ht (e ▸ hvt), rfl, t, ht, hat, hbt, hvt⟩
    intro e he x hx y hy hlen
    rcases hedge e he with ⟨he', hne⟩ | ⟨v, hvp, rfl, t, ht, hat, hbt, hvt⟩
    · rw [hwold x y (hne x hx) (hne y hy)] at hlen
      obtain ⟨u, hu, hfu⟩ := h.long e (Finset.mem_of_mem_erase he') x hx y hy hlen
      by_cases hab' : a ∈ u ∧ b ∈ u
      swap
      · exact ⟨u, mem_splitEdge.2 ⟨u, hu, .inl ⟨hab', rfl⟩⟩, (hold' hu).1.trans hfu⟩
      by_cases hus : u = s
      · exact absurd (hfu.symm.trans (hus ▸ hfree)) (Finset.mem_erase.1 he').1
      obtain ⟨d, hda, hdb, hds, hu', hft, -, -⟩ :=
        hor u hu hus (by simp [Finset.insert_subset_iff, hab'.1, hab'.2])
      have hdp : d ≠ p := fun e => hpS hu (by rw [hu', e]; simp)
      obtain ⟨d', -, -, -, he'', -, e2⟩ := hsp.exists_eq hu hab'.1 hab'.2
      obtain rfl : d = d' := by
        have : d ∈ ({a, b, d'} : Finset V) := he'' ▸ (hu' ▸ by simp)
        simpa [hda, hdb] using this
      exact ⟨_, mem_splitEdge.2 ⟨u, hu, .inr ⟨hab'.1, hab'.2, .inr e2.symm⟩⟩,
        (hT₁ d hda hdb (fun e => hds (e ▸ hcs)) hdp).1.trans (hft.symm.trans hfu)⟩
    rcases eq_or_ne v a with rfl | hva
    · exact ⟨_, hm₁.2, hS₂.1⟩
    rcases eq_or_ne v b with rfl | hvb
    · exact ⟨_, hm₁.1, hS₁.1⟩
    by_cases hts : t = s
    · have hvc : v = c := by simpa [hts, hseq, hva, hvb] using hvt
      subst v
      exfalso
      have hnil : wd' p c = [] ∧ wd' c p = [] :=
        ⟨by rw [hwnew c hpc.symm, hfs c hcs, h.diag],
          by rw [hsymm p c, hwnew c hpc.symm, hfs c hcs, h.diag]; rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [hdiag, hnil] at hlen
    obtain ⟨d, hda, hdb, hds, ht', -⟩ :=
      hor t ht hts (by simp [Finset.insert_subset_iff, hat, hbt])
    obtain rfl : v = d := by
      rw [ht'] at hvt
      simpa [hva, hvb] using hvt
    obtain ⟨d', -, -, -, he'', e1, -⟩ := hsp.exists_eq ht hat hbt
    obtain rfl : v = d' := by
      have : v ∈ ({a, b, d'} : Finset V) := he'' ▸ hvt
      simpa [hva, hvb] using this
    exact ⟨_, mem_splitEdge.2 ⟨t, ht, .inr ⟨hat, hbt, .inl e1.symm⟩⟩,
      (hT₁ v hda hdb (fun e => hds (e ▸ hcs)) hvp).2.2.1⟩

/-- **One midpoint.**  The new vertex takes the words of the third corner. -/
theorem IsSpineWords.exists_split (h : IsSpineWords S ψ I V₀ wd free rank) (hψ : IsCocycle S ψ)
    (hsp : IsSplittable S a b p) (hs : s ∈ S) (hca : c ≠ a) (hcb : c ≠ b) (hseq : s = {a, b, c})
    (hw : wd a b = wd a c ++ wd c b) (hfree : free s = {a, b})
    (hac : wd a c ≠ []) (hcb' : wd c b ≠ [])
    (hor : ∀ t ∈ S, t ≠ s → {a, b} ⊆ t → ∃ d, d ≠ a ∧ d ≠ b ∧ d ∉ s ∧ t = {a, b, d} ∧
      free t = {a, d} ∧ wd a d = wd a b ++ wd b d ∧ rank t < rank s)
    {ψ' : V → V → FreeGroup κ} (hψ' : IsCocycle (splitEdge S a b p) ψ')
    (hold : ∀ x y, x ≠ p → y ≠ p → ψ' x y = ψ x y)
    (hnew : ∀ x, x ≠ p → ψ' p x = ψ c a * ψ a x) :
    ∃ wd' free' rank', IsSpineWords (splitEdge S a b p) ψ' I V₀ wd' free' rank' ∧
      ∀ M, (∀ e ∈ edges S, ∀ x ∈ e, ∀ y ∈ e, (wd x y).length ≤ M) → (wd a b).length = M →
        ∀ e ∈ edges (splitEdge S a b p), ∀ x ∈ e, ∀ y ∈ e, (wd' x y).length < M ∨
          (e ∈ (edges S).erase {a, b} ∧ wd' x y = wd x y) := by
  classical
  have hab := hsp.ne
  obtain ⟨hpa, hpb⟩ := hsp.ne_ends
  have hpS : ∀ {t}, t ∈ S → p ∉ t := fun ht => hsp.notMem_of_mem ht
  have hpc : p ≠ c := fun e => hpS hs (by rw [hseq, e]; simp)
  have has : a ∈ s := hseq ▸ by simp
  have hbs : b ∈ s := hseq ▸ by simp
  have hcs : c ∈ s := hseq ▸ by simp
  set f : V → List (κ × Bool) := fun x => if x ∈ s then wd c x else wd c b ++ wd b x with hfdef
  set wd' : V → V → List (κ × Bool) := fun x y =>
    if x = p then (if y = p then [] else f y) else if y = p then invRev (f x) else wd x y with hwd'
  have hwold : ∀ x y, x ≠ p → y ≠ p → wd' x y = wd x y := fun x y hx hy => by
    simp [hwd', hx, hy]
  have hwnew : ∀ x, x ≠ p → wd' p x = f x := fun x hx => by simp [hwd', hx]
  have hfs : ∀ x ∈ s, f x = wd c x := fun x hx => if_pos hx
  have hsymm : ∀ x y, wd' y x = invRev (wd' x y) := fun x y => by
    by_cases hx : x = p <;> by_cases hy : y = p <;> simp [hwd', hx, hy, ← h.symm]
  have hdiag : ∀ x, wd' x x = [] := fun x => by
    by_cases hx : x = p <;> simp [hwd', hx, h.diag]
  obtain ⟨free', rank', hspec, hrank, hlong⟩ :=
    h.exists_split_free hsp hs hca hcb hseq hw hfree hor hdiag hsymm hwold hwnew
  have hparent : ∀ u ∈ splitEdge S a b p, ∀ x ∈ u, x ≠ p →
      ∃ t ∈ S, x ∈ t ∧ (p ∈ u → a ∈ t ∧ b ∈ t) ∧ ∀ y ∈ u, y ≠ p → y ∈ t := by
    intro u hu x hx hxp
    obtain ⟨t, ht, ⟨-, rfl⟩ | ⟨hat, hbt, hu'⟩⟩ := mem_splitEdge.1 hu
    · exact ⟨u, ht, hx, fun hp => absurd hp (hpS ht), fun _ hy _ => hy⟩
    have : ∀ y ∈ u, y ≠ p → y ∈ t := fun y hy hyp => by
      rcases hu' with rfl | rfl <;>
        exact Finset.mem_of_mem_erase ((Finset.mem_insert.1 hy).resolve_left hyp)
    exact ⟨t, ht, this x hx hxp, fun _ => ⟨hat, hbt⟩, this⟩
  have hvalue : ∀ x, x ≠ p → (∃ t ∈ S, a ∈ t ∧ b ∈ t ∧ x ∈ t) →
      FreeGroup.mk (f x) = ψ' p x := by
    intro x hxp hx
    rw [hnew x hxp]
    by_cases hxs : x ∈ s
    · rw [hfs x hxs, h.value s hs c hcs x hxs, hψ.mul s hs c hcs a has x hxs]
    · obtain ⟨t, ht, hat, hbt, hxt⟩ := hx
      rw [show f x = wd c b ++ wd b x from if_neg hxs, ← mul_mk, h.value s hs c hcs b hbs,
        h.value t ht b hbt x hxt, ← hψ.mul s hs c hcs a has b hbs, mul_assoc,
        hψ.mul t ht a hat b hbt x hxt]
  have hlett : ∀ x, (∃ t ∈ S, a ∈ t ∧ b ∈ t ∧ x ∈ t) → ∀ l ∈ f x, l.1 ∈ I := by
    intro x hx l hl
    by_cases hxs : x ∈ s
    · exact h.letters s hs c hcs x hxs l (hfs x hxs ▸ hl)
    · obtain ⟨t, ht, -, hbt, hxt⟩ := hx
      rw [show f x = wd c b ++ wd b x from if_neg hxs] at hl
      exact (List.mem_append.1 hl).elim (h.letters s hs c hcs b hbs l)
        (h.letters t ht b hbt x hxt l)
  have hinv : ∀ {L : List (κ × Bool)}, (∀ l ∈ L, l.1 ∈ I) → ∀ l ∈ invRev L, l.1 ∈ I := by
    intro L hL l hl
    simp only [invRev, List.mem_reverse, List.mem_map] at hl
    obtain ⟨l', hl', rfl⟩ := hl
    exact hL l' hl'
  have hcorner : ∀ u ∈ splitEdge S a b p, p ∈ u → ∀ x ∈ u, x ≠ p →
      ∃ t ∈ S, a ∈ t ∧ b ∈ t ∧ x ∈ t := fun u hu hp x hx hxp =>
    let ⟨t, ht, hxt, hab', _⟩ := hparent u hu x hx hxp
    ⟨t, ht, (hab' hp).1, (hab' hp).2, hxt⟩
  have hm₁ : ({p, b, c} : Finset V) ∈ splitEdge S a b p ∧
      ({p, a, c} : Finset V) ∈ splitEdge S a b p := by
    obtain ⟨c', -, -, -, he, e1, e2⟩ := hsp.exists_eq hs has hbs
    obtain rfl : c = c' := by
      have : c ∈ ({a, b, c'} : Finset V) := he ▸ hcs
      simpa [hca, hcb] using this
    exact ⟨mem_splitEdge.2 ⟨s, hs, .inr ⟨has, hbs, .inl e1.symm⟩⟩,
      mem_splitEdge.2 ⟨s, hs, .inr ⟨has, hbs, .inr e2.symm⟩⟩⟩
  refine ⟨wd', free', rank', ⟨hdiag, hsymm, ?_, ?_, hspec, hrank, hlong, ?_, ?_⟩, ?_⟩
  · -- values
    intro u hu x hx y hy
    by_cases hxp : x = p
    · subst hxp
      by_cases hyp : y = x
      · rw [hyp, hdiag, hψ'.self]; rfl
      · rw [hwnew y hyp, hvalue y hyp (hcorner u hu hx y hy hyp)]
    by_cases hyp : y = p
    · subst hyp
      rw [hsymm y x, hwnew x hxp, ← inv_mk, hvalue x hxp (hcorner u hu hy x hx hxp), ← hψ'.inv]
    obtain ⟨u₀, hu₀, hxu, -, hsub⟩ := hparent u hu x hx hxp
    rw [hwold x y hxp hyp, hold x y hxp hyp]
    exact h.value u₀ hu₀ x hxu y (hsub y hy hyp)
  · -- letters
    intro u hu x hx y hy
    by_cases hxp : x = p
    · subst hxp
      by_cases hyp : y = x
      · simp [hyp, hdiag]
      · rw [hwnew y hyp]
        exact hlett y (hcorner u hu hx y hy hyp)
    by_cases hyp : y = p
    · subst hyp
      rw [hsymm y x, hwnew x hxp]
      exact hinv (hlett x (hcorner u hu hy x hx hxp))
    obtain ⟨u₀, hu₀, hxu, -, hsub⟩ := hparent u hu x hx hxp
    rw [hwold x y hxp hyp]
    exact h.letters u₀ hu₀ x hxu y (hsub y hy hyp)
  · -- the links
    intro x hx
    have hlift : ∀ {y z}, Relation.ReflTransGen
        (EdgeLinked ((edges S).filter fun e => ∀ a ∈ e, ∀ b ∈ e, wd a b = [])) y z →
        Relation.ReflTransGen (EdgeLinked ((edges (splitEdge S a b p)).filter
          fun e => ∀ a ∈ e, ∀ b ∈ e, wd' a b = [])) y z := by
      intro y z hyz
      refine Relation.ReflTransGen.mono (fun y z ⟨e, he, hye, hze⟩ => ⟨e, ?_, hye, hze⟩) _ _ hyz
      obtain ⟨he, hnil⟩ := Finset.mem_filter.1 he
      have hne : e ≠ {a, b} := fun e' => hac (List.append_eq_nil_iff.1
        (hw ▸ hnil a (by simp [e']) b (by simp [e']))).1
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      refine Finset.mem_filter.2 ⟨by
        rw [hsp.edges_splitEdge]
        exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne, he⟩), fun x hx y hy => ?_⟩
      rw [hwold x y (fun e => hpS ht (e ▸ het hx)) fun e => hpS ht (e ▸ het hy)]
      exact hnil x hx y hy
    rw [hsp.vertices_splitEdge, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · obtain ⟨v, hv, hcv⟩ := h.linked c (TriangleSurface.mem_vertices.2 ⟨s, hs, hcs⟩)
      refine ⟨v, hv, (hlift hcv).head ⟨{x, c}, Finset.mem_filter.2 ⟨?_, ?_⟩, by simp, by simp⟩⟩
      · exact TriangleSurface.mem_edges.2 ⟨Finset.card_pair hpc, _, hm₁.1,
          by simp [Finset.insert_subset_iff]⟩
      · simp [hdiag, hwnew c hpc.symm, hsymm x c, hfs c hcs, h.diag]
    · obtain ⟨v, hv, hxv⟩ := h.linked x hx
      exact ⟨v, hv, hlift hxv⟩
  · -- the ends
    intro i hi
    rw [← h.ends i hi]
    have hsame : ∀ e ∈ edges S, edgeCount wd' i e = edgeCount wd i e := fun e he => by
      obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
      exact Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        rw [hwold x y (fun e => hpS ht (e ▸ het hx)) fun e => hpS ht (e ▸ het hy)]
    rw [hsp.boundary_splitEdge]
    split_ifs with hb
    swap
    · exact Finset.sum_congr rfl fun e he => hsame e (boundary_subset_edges he)
    have hne : ({p, a} : Finset V) ≠ {p, b} := fun e => by
      have : a ∈ ({p, b} : Finset V) := e ▸ by simp
      simp [hpa.symm, hab] at this
    rw [Finset.sum_union, Finset.sum_pair hne, ← Finset.add_sum_erase _ _ hb, add_comm]
    · congr 1
      · rw [edgeCount_pair hdiag hsymm i hpa, edgeCount_pair hdiag hsymm i hpb,
          edgeCount_pair h.diag h.symm i hab, hwnew a hpa.symm, hwnew b hpb.symm, hfs a has,
          hfs b hbs, hw, h.symm a c, countP_invRev, List.countP_append]
        omega
      · exact Finset.sum_congr rfl fun e he =>
          hsame e (boundary_subset_edges (Finset.mem_of_mem_erase he))
    · refine Finset.disjoint_left.2 fun e he he' => ?_
      obtain ⟨-, t, ht, het⟩ :=
        TriangleSurface.mem_edges.1 (boundary_subset_edges (Finset.mem_of_mem_erase he))
      simp only [Finset.mem_insert, Finset.mem_singleton] at he'
      rcases he' with rfl | rfl <;> exact hpS ht (het (by simp))
  · -- the lengths
    have hedge : ∀ e ∈ edges (splitEdge S a b p),
        (e ∈ (edges S).erase {a, b} ∧ ∀ x ∈ e, x ≠ p) ∨
          ∃ v, v ≠ p ∧ e = {p, v} ∧ ∃ t ∈ S, a ∈ t ∧ b ∈ t ∧ v ∈ t := by
      intro e he
      rw [hsp.edges_splitEdge, Finset.mem_union, Finset.mem_image] at he
      rcases he with he | ⟨v, hv, rfl⟩
      · obtain ⟨-, t, ht, het⟩ := TriangleSurface.mem_edges.1 (Finset.mem_of_mem_erase he)
        exact .inl ⟨he, fun x hx e => hpS ht (e ▸ het hx)⟩
      · obtain ⟨t, ht, hat, hbt, hvt⟩ := IsSplittable.mem_corners.1 hv
        exact .inr ⟨v, fun e => hpS ht (e ▸ hvt), rfl, t, ht, hat, hbt, hvt⟩
    intro M hle hM e he x hx y hy
    rcases hedge e he with ⟨he', hne⟩ | ⟨v, hvp, rfl, t, ht, hat, hbt, hvt⟩
    · exact .inr ⟨he', hwold x y (hne x hx) (hne y hy)⟩
    left
    have h1 := List.length_pos_iff.2 hac
    have h2 := List.length_pos_iff.2 hcb'
    rw [hw, List.length_append] at hM
    have hf : (f v).length < M := by
      by_cases hvs : v ∈ s
      · rw [hfs v hvs]
        rw [hseq] at hvs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvs
        rcases hvs with rfl | rfl | rfl
        · rw [h.symm v c, invRev_length]; omega
        · omega
        · rw [h.diag, List.length_nil]; omega
      · obtain ⟨d, hda, hdb, -, ht', -, hwad, -⟩ :=
          hor t ht (fun e => hvs (e ▸ hvt)) (by simp [Finset.insert_subset_iff, hat, hbt])
        obtain rfl : v = d := by
          rw [ht'] at hvt
          simpa [show v ≠ a from fun e => hvs (e ▸ has),
            show v ≠ b from fun e => hvs (e ▸ hbs)] using hvt
        have := hle {a, v} (TriangleSurface.mem_edges.2 ⟨Finset.card_pair hda.symm, t, ht,
          by simp [Finset.insert_subset_iff, hat, hvt]⟩) a (by simp) v (by simp)
        rw [hwad, hw, List.length_append, List.length_append] at this
        rw [show f v = wd c b ++ wd b v from if_neg hvs, List.length_append]
        omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · rw [hdiag, List.length_nil]; omega
    · rwa [hwnew y hvp]
    · rwa [hsymm, invRev_length, hwnew x hvp]
    · rw [hdiag, List.length_nil]; omega

end State

end LowDimensionalTopology.Tower
