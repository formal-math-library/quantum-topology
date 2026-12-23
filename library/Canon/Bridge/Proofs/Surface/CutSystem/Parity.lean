/-
Crossing parities of two curves which separate together.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Sides

/-!
# Two curves which separate together

When two disjoint curves separate an open connected set together and neither alone, a curve of
the set crosses their union an even number of times.

## Main results

* `Canon.even_ncard_add_of_separating`
* `Canon.IsIsotopicToIdIn.isPreconnected_diff_iff`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A curve crosses two curves which separate only together evenly often in all. -/
theorem even_ncard_add_of_separating (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b g : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) (hsep : ¬ IsPreconnected ((U \ a.range) \ b.range))
    (hg : g.range ⊆ U) (hta : a.IsTransverse g) (htb : b.IsTransverse g) :
    Even ((a.range ∩ g.range).ncard + (b.range ∩ g.range).ncard) := by
  set V := U \ a.range with hV
  obtain ⟨eb, heb, hebb, hebV⟩ := exists_annularBand_subset o (hU.sdiff a.isCompact_range.isClosed)
    (subset_sdiff.2 ⟨hb, hab.symm⟩)
  obtain ⟨A, B, hA, hB, -, -, hAB, hcov, hpb, hnb', -, -⟩ :=
    exists_parts_of_not_isPreconnected_diff (hU.sdiff a.isCompact_range.isClosed) hna hsep heb
      (fun t => congrArg (fun c : SimpleClosedCurve (𝓡 2) F => c t) hebb) hebV
  obtain ⟨ea, hea, heaa, heaU⟩ := exists_annularBand_subset o (hU.sdiff b.isCompact_range.isClosed)
    (subset_sdiff.2 ⟨ha, hab⟩)
  have hac : ∀ t, ea (t, 0) = a t := fun t =>
    congrArg (fun c : SimpleClosedCurve (𝓡 2) F => c t) heaa
  have hoff : ∀ S : Set ℝ, (0 : ℝ) ∉ S → ea '' (univ ×ˢ S) ⊆ A ∪ B := fun S hS z hz => by
    rw [hcov]
    have hz' := heaU (image_subset_range _ _ hz)
    exact ⟨⟨hz'.1, hea.image_prod_subset_compl hac hS hz⟩, hz'.2⟩
  have hp := hea.isConnected_image_prod (isConnected_Ioi (a := (0 : ℝ)))
  have hn := hea.isConnected_image_prod (isConnected_Iio (a := (0 : ℝ)))
  have hside : ∀ {P Q : Set F}, IsOpen P → IsOpen Q → Disjoint P Q → P ∪ Q = V \ b.range →
      Q.Nonempty → ea '' (univ ×ˢ Ioi 0) ⊆ P → ea '' (univ ×ˢ Iio 0) ⊆ P → False := by
    intro P Q hP hQ hPQ hPQV hQne hp' hn'
    obtain ⟨q, hq⟩ := hQne
    obtain ⟨x, hx, hxP, hxQ⟩ := hnb (P ∪ range ea) Q (hP.union hea.isOpen_range) hQ (fun z hz => by
        by_cases hza : z ∈ a.range
        · obtain ⟨t, rfl⟩ := hza
          exact .inl (.inr ⟨(t, 0), hac t⟩)
        · have : z ∈ P ∪ Q := hPQV.symm ▸ ⟨⟨hz.1, hza⟩, hz.2⟩
          exact this.imp_left .inl)
      ⟨_, ⟨ha ⟨0, rfl⟩, disjoint_left.1 hab ⟨0, rfl⟩⟩, .inr ⟨(0, 0), hac 0⟩⟩
      ⟨q, by
        have : q ∈ V \ b.range := hPQV ▸ .inr hq
        exact ⟨⟨this.1.1, this.2⟩, hq⟩⟩
    rcases hxP with h | h
    · exact disjoint_left.1 hPQ h hxQ
    · rcases IsAnnularBand.range_subset_sides hac h with (h' | h') | h'
      · exact disjoint_left.1 hPQ (hp' h') hxQ
      · have : x ∈ V \ b.range := hPQV ▸ .inr hxQ
        exact this.1.2 h'
      · exact disjoint_left.1 hPQ (hn' h') hxQ
  have hBne : B.Nonempty := ⟨_, hnb' ⟨(0, -1), ⟨trivial, by norm_num⟩, rfl⟩⟩
  have hAne : A.Nonempty := ⟨_, hpb ⟨(0, 1), ⟨trivial, by norm_num⟩, rfl⟩⟩
  -- the band of the first curve has one side in either part, as has that of the second
  obtain ⟨e, he, hec, hep, hen⟩ : ∃ e, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = a t) ∧
      e '' (univ ×ˢ Ioi 0) ⊆ A ∧ e '' (univ ×ˢ Iio 0) ⊆ B := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hp.isPreconnected A B hA hB (hoff _ self_notMem_Ioi)
      (by rw [hAB.inter_eq, inter_empty]) with h₁ | h₁ <;>
    rcases isPreconnected_iff_subset_of_disjoint.1 hn.isPreconnected A B hA hB (hoff _ self_notMem_Iio)
      (by rw [hAB.inter_eq, inter_empty]) with h₂ | h₂
    · exact absurd h₂ fun h₂ => hside hA hB hAB hcov hBne h₁ h₂
    · exact ⟨ea, hea, hac, h₁, h₂⟩
    · refine ⟨_, hea.flip, fun t => by simpa using hac t, ?_, ?_⟩ <;>
        rintro - ⟨⟨x, y⟩, ⟨-, hy⟩, rfl⟩
      · exact h₂ ⟨(x, -y), ⟨trivial, show -y < 0 from neg_neg_iff_pos.2 hy⟩, rfl⟩
      · exact h₁ ⟨(x, -y), ⟨trivial, show 0 < -y from neg_pos.2 (show y < 0 from hy)⟩, rfl⟩
    · exact absurd h₂ fun h₂ => hside hB hA hAB.symm (by rw [union_comm, hcov]) hAne h₁ h₂
  have heven := even_ncard_inter_of_sides (γ := fun i : Bool => bif i then a else b)
    (e := fun i : Bool => bif i then e else eb) (Bool.rec heb he)
    (Bool.rec (fun t => congrArg (fun c : SimpleClosedCurve (𝓡 2) F => c t) hebb) hec)
    (δ := fun _ => 1) (fun _ => one_pos) hA hB hAB
    (Bool.rec ((image_mono (prod_mono Subset.rfl fun _ h => h.1)).trans hpb)
      ((image_mono (prod_mono Subset.rfl fun _ h => h.1)).trans hep))
    (Bool.rec ((image_mono (prod_mono Subset.rfl fun _ h => h.2)).trans hnb')
      ((image_mono (prod_mono Subset.rfl fun _ h => h.2)).trans hen)) (g := g)
    (by
      rw [hcov, disjoint_iUnion_right]
      rintro (_ | _)
      exacts [disjoint_sdiff_left, disjoint_sdiff_left.mono_left sdiff_subset])
    (by
      rw [hcov]
      exact fun z hz => ⟨⟨hg hz.1, fun h => hz.2 (mem_iUnion.2 ⟨true, h⟩)⟩,
        fun h => hz.2 (mem_iUnion.2 ⟨false, h⟩)⟩)
    (Bool.rec htb hta)
  have hun : ((⋃ i : Bool, ((bif i then a else b) : SimpleClosedCurve (𝓡 2) F).range) ∩ g.range) =
      a.range ∩ g.range ∪ b.range ∩ g.range := by
    rw [← union_inter_distrib_right]
    ext z
    simp [or_comm]
  rwa [hun, ncard_union_eq (hab.mono inter_subset_left inter_subset_left)
    (finite_inter_range o hta) (finite_inter_range o htb)] at heven

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- An isotopy inside a set carries the rest of the set left by a curve to that left by its
image, so keeps whether the curve separates it. -/
theorem IsIsotopicToIdIn.isPreconnected_diff_iff {O S B : Set F} {h : F → F}
    (hh : IsIsotopicToIdIn (𝓡 2) O h) (hOS : O ⊆ S) :
    IsPreconnected (S \ h '' B) ↔ IsPreconnected (S \ B) := by
  obtain ⟨φ, rfl⟩ := hh.exists_diffeomorph
  have hS : φ '' S = S := image_eq_of_eqOn_compl φ.bijective fun z hz =>
    hh.apply_of_notMem fun h => hz (hOS h)
  have key : φ '' (S \ B) = S \ φ '' B := by
    rw [image_sdiff (f := ⇑φ) φ.bijective.1, hS]
  rw [← key]
  exact φ.toHomeomorph.isPreconnected_image

end Canon
