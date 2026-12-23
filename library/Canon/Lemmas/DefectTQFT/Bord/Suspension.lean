/-
Vertices whose link is two end cones glued along a link.
-/
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.DefectTQFT.Bord.Bordism

/-!
# Suspensions of links

* `DefectTQFT.StratifiedComplex.link_endCone`: the link of the apex of an outgoing end cone.
* `DefectTQFT.isModelledAt_of_link_cones`: a vertex of a complex of shift `0` whose link consists
  of an incoming and an outgoing cone on the link of a vertex of an object is modelled on the
  defect data, in the stratum of that vertex.
-/

open Finset

noncomputable section

universe u

namespace DefectTQFT

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u}

/-- The incoming end cone is the outgoing one with all orientations reversed. -/
theorem endCone_neg_one (M : StratifiedComplex L (c + 1)) (v : ℕ) :
    M.endCone v (-1) = (M.endCone v 1).reverse := by
  refine ext_of_isTop (fun _ => rfl) fun s hs => ?_
  rw [orient_reverse (P := M.endCone v 1) hs]
  obtain ⟨x, hx, hc⟩ := hs
  simp only [endCone, topOrient]
  rw [if_pos ⟨x, hx, hc⟩, if_pos ⟨x, hx, hc⟩]
  simp

/-- An end cone is a cone at its apex. -/
theorem isConeAt_endCone (M : StratifiedComplex L (c + 1)) {v : ℕ} (hv : v ∈ M.vertices)
    (κ : ℤˣ) : IsConeAt (M.endCone v κ) 0 := by
  have h : ∀ s : Finset ℕ, s.Nonempty →
      (M.endCone v κ).label (insert 0 s) = (M.endCone v κ).label s := fun s hs => by
    show (if insert 0 s = ∅ ∨ v ∈ ((insert 0 s).erase 0).image (· - 1) then none
      else M.label (insert v (((insert 0 s).erase 0).image (· - 1)))) =
      (if s = ∅ ∨ v ∈ (s.erase 0).image (· - 1) then none
      else M.label (insert v ((s.erase 0).image (· - 1))))
    rw [show (insert 0 s).erase 0 = s.erase 0 by
      by_cases h0 : 0 ∈ s
      · rw [insert_eq_of_mem h0]
      · rw [erase_insert h0, erase_eq_of_notMem h0]]
    exact if_congr (or_congr_left (iff_of_false (Finset.insert_ne_empty 0 s) hs.ne_empty)) rfl rfl
  refine ⟨?_, fun s hs => ?_, fun s hs _ => h s (nonempty_of_mem_faces hs)⟩
  · have : ({0} : Finset ℕ).erase 0 = ∅ := erase_singleton 0
    change ((if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
      else M.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1))))).isSome
    rw [this, image_empty, if_neg (by simp)]
    exact hv
  · rw [mem_faces, h s (nonempty_of_mem_faces hs)]
    exact hs

/-- The link of the apex of the outgoing end cone is the link of the vertex, moved up by one. -/
theorem link_endCone (M : StratifiedComplex L (c + 1)) {v : ℕ} :
    (M.endCone v 1).link 0 = (M.link v).map (· + 1) := by
  have hsub : ∀ s : Finset ℕ, (s.image (· + 1)).image (· - 1) = s := fun s => by
    rw [image_image]
    exact (image_congr fun a _ => Nat.add_sub_cancel a 1).trans image_id
  have h0 : ∀ s : Finset ℕ, 0 ∉ s.image (· + 1) := fun s h => by simp at h
  have hlab : ∀ s ∈ (M.link v).faces,
      ((M.endCone v 1).link 0).label (s.image (· + 1)) = (M.link v).label s := fun s hs => by
    obtain ⟨hvs, hne, hins⟩ := mem_faces_link.1 hs
    rw [label_link_of_mem hs]
    change (if 0 ∈ s.image (· + 1) ∨ s.image (· + 1) = ∅ then none else
      (M.endCone v 1).label (insert 0 (s.image (· + 1)))) = _
    rw [if_neg (not_or.2 ⟨h0 s, (hne.image _).ne_empty⟩)]
    change (if _ ∨ v ∈ ((insert 0 (s.image (· + 1))).erase 0).image (· - 1) then none else
      M.label (insert v (((insert 0 (s.image (· + 1))).erase 0).image (· - 1)))) = _
    rw [erase_insert (h0 s), hsub, if_neg (not_or.2 ⟨insert_ne_empty _ _, hvs⟩)]
  refine eq_map (fun a _ b _ h => by simpa using h) hlab (fun t ht => ?_) fun s hs => ?_
  · obtain ⟨h0t, hne, hins⟩ := mem_faces_link.1 ht
    have ht' : t = (t.image (· - 1)).image (· + 1) := by
      rw [image_image]
      exact ((image_congr fun a ha => Nat.succ_pred_eq_of_ne_zero fun h : a = 0 =>
        h0t (h ▸ ha)).trans image_id).symm
    have hins' : ((if insert 0 t = ∅ ∨ v ∈ ((insert 0 t).erase 0).image (· - 1) then none
        else M.label (insert v (((insert 0 t).erase 0).image (· - 1))))).isSome := hins
    rw [erase_insert h0t] at hins'
    split_ifs at hins' with h
    · simp at hins'
    · exact ⟨_, mem_faces_link.2 ⟨(not_or.1 h).2, hne.image _, hins'⟩, ht'.symm⟩
  · obtain ⟨hvs, hne, hins⟩ := mem_faces_link.1 hs.mem_faces
    have htop : ((M.endCone v 1).link 0).IsTop (s.image (· + 1)) := by
      obtain ⟨x, hx, hc⟩ := hs
      exact ⟨x, (hlab s (mem_faces.2 (by rw [hx]; rfl))).trans hx,
        by rwa [card_image_of_injective _ fun a b h => by simpa using h]⟩
    rw [orient_link htop, orient_link hs]
    obtain ⟨x, hx, hc⟩ := (isTop_link htop.mem_faces).1 htop
    change topOrient _ _ _ (insert 0 (s.image (· + 1))) * _ = _
    simp only [topOrient]
    rw [if_pos ⟨x, hx, hc⟩, erase_insert (h0 s), hsub, card_image_of_injective _
      fun a b h => by simpa using h, shuffleSign_singleton_right (s.image (· + 1)),
      filter_true_of_mem fun a ha => Nat.pos_of_ne_zero fun h => h0 s (h ▸ ha),
      card_image_of_injective _ fun a b h => by simpa using h,
      show relabelSign (· + 1) s = 1 by
        rw [relabelSign, filter_eq_empty_iff.2 fun p _ h => absurd h.2 (by omega)]; simp]
    simp only [one_mul, mul_one, mul_assoc, Int.units_mul_self]

/-- The coordinates that weights give depend only on the vertices where they do not vanish. -/
theorem markPoint_eq_of_subset {f : ℕ → ℕ} {s t : Finset ℕ} (h : s ⊆ t) {w : ℕ → ℝ}
    (hw : ∀ v ∈ t, v ∉ s → w v = 0) : markPoint f t w = markPoint f s w :=
  funext fun _ => (sum_subset (filter_subset_filter _ h) fun v hv hv' => hw v (mem_filter.1 hv).1
    fun hvs => hv' (mem_filter.2 ⟨hvs, (mem_filter.1 hv).2⟩)).symm

end StratifiedComplex

open StratifiedComplex

variable {n : ℕ} {D : DefectData.{u} n}

/-- A vertex whose link consists of an incoming and an outgoing end cone on the link of the vertex
`v` of an object, glued along it, is modelled on the defect data. -/
theorem isModelledAt_of_link_cones {M : DefectObj D} {v : ℕ} (hv : v ∈ M.complex.vertices)
    (P : StratifiedComplex D.Label 0) (w : ℕ) (hlab : P.label {w} = M.complex.label {v})
    (K₁ K₂ : StratifiedComplex D.Label 1) (h₁ : Sub K₁ (P.link w)) (h₂ : Sub K₂ (P.link w))
    (hcov : (P.link w).faces ⊆ K₁.faces ∪ K₂.faces) (f : ℕ → ℕ)
    (hcap : ∀ s ∈ K₁.faces, s ∈ K₂.faces → ∃ t ∈ (M.complex.link v).faces, t.image f = s)
    (e₁ : EquivalentRel (M.complex.link v).faces (K₁, f) (M.complex.endCone v (-1), (· + 1)))
    (e₂ : EquivalentRel (M.complex.link v).faces (K₂, f) (M.complex.endCone v 1, (· + 1))) :
    IsModelledAt D.adjacency P w := by
  classical
  obtain ⟨x, o, hx, hi, hcase⟩ := M.isModelled v hv
  suffices key : ∀ (S : StratifiedComplex D.Label (x.1 + 1)),
      ((x.1 : ℕ) = 1 → o = M.complex.orient {v}) →
      Iso (M.complex.link v) (joinSphere 2 x o S) →
      Nonempty (Iso (P.link w) (joinSphere 1 x o S)) by
    refine ⟨x, o, hlab.trans hx, Nat.zero_le _, ?_⟩
    rcases hcase with ⟨hlast, ho, ⟨e⟩⟩ | ⟨i, y, ε, S, hxy, hS, ho, hε, -, ⟨e⟩⟩
    · exact Or.inl ⟨hlast, fun h => absurd h (by omega), key _ ho e⟩
    · subst hxy
      have hi' : 1 ≤ (i : ℕ) := hi
      obtain rfl := hε hi'
      refine Or.inr ⟨i, y, 1, S, rfl, hS, fun h => absurd h (by omega), fun _ => rfl,
        fun h => absurd h (by omega), key S (fun h => ?_) e⟩
      rw [← ho h, mul_one]
  intro S ho e
  set A := 2 * (x.1 : ℕ)
  set V := (M.complex.link v).vertexFinset
  have hQ := isConeAt_topCone x o S hi
  have hP := isConeAt_endCone M.complex hv 1
  -- the isomorphism of the links of the apices, and the coned one
  have hl : ∃ l : Iso ((M.complex.endCone v 1).link 0) ((topCone x o S).link A),
      ∀ z : (M.complex.link v).Space, ∃ q, q.1 = markPoint (· + 1) V z.1 ∧
        (l.toHomeomorph q).1 = (e.toHomeomorph z).1 := by
    rw [link_topCone x o S hi, link_endCone]
    obtain ⟨m, hm⟩ := exists_iso_map (M.complex.link v) (f := (· + 1))
      fun a _ b _ h => by simpa using h
    exact ⟨m.symm.trans e, fun z => ⟨m.toHomeomorph z, hm z,
      congrArg (fun a => (e.toHomeomorph a).1) (m.toHomeomorph.symm_apply_apply z)⟩⟩
  obtain ⟨l, hl⟩ := hl
  have hlabapex : (M.complex.endCone v 1).label {0} = some x := by
    change (if ({0} : Finset ℕ) = ∅ ∨ v ∈ (({0} : Finset ℕ).erase 0).image (· - 1) then none
      else M.complex.label (insert v ((({0} : Finset ℕ).erase 0).image (· - 1)))) = _
    simp [hx]
  have hlabA : (topCone x o S).label {A} = some x := by
    rw [label_topCone x o S hQ.apex, label_joinSphere_one,
      if_neg, if_pos]
    · ext m
      simp [mem_oddPart, show 2 * m + 1 ≠ 2 * (x.1 : ℕ) by omega]
    · simp only [singleton_ne_empty, false_or, not_not,
        show evenPart ({2 * (x.1 : ℕ)} : Finset ℕ) = {(x.1 : ℕ)} by ext m; simp [mem_evenPart]]
      refine (ssubset_iff_of_subset (singleton_subset_iff.2 (self_mem_range_succ _))).2
        ⟨0, by simp, ?_⟩
      simp only [mem_singleton]
      omega
  have hor : (M.complex.endCone v 1).orient {0} = (topCone x o S).orient {A} := by
    by_cases h1 : (x.1 : ℕ) = 1
    · have hT0 : (M.complex.endCone v 1).IsTop {0} := ⟨x, hlabapex, by simp [h1]⟩
      have hTA : (topCone x o S).IsTop {A} := ⟨x, hlabA, by simp [h1]⟩
      rw [show (topCone x o S).orient {A} = (joinSphere 1 x o S).orient {A} from
        ((sub_restrict _ _ _).orient_eq _ hTA).symm]
      obtain ⟨y, hy, hyc⟩ := hT0
      obtain ⟨z, hz, hzc⟩ := (sub_restrict _ _ _).isTop hTA
      simp only [StratifiedComplex.endCone, joinSphere, topOrient]
      rw [if_pos ⟨y, hy, hyc⟩, if_pos ⟨z, hz, hzc⟩]
      have hev : evenPart ({A} : Finset ℕ) = {1} := by ext m; simp [mem_evenPart, A, h1]
      have hod : oddPart ({A} : Finset ℕ) = ∅ := by
        ext m
        simp [mem_oddPart, A, h1, show 2 * m + 1 ≠ 2 * 1 by omega]
      rw [hev, hod,
        show range ((x.1 : ℕ) + 1 - 1 + 1) \ ({1} : Finset ℕ) = {0} by rw [h1]; decide]
      simp [shuffleSign, ho h1]
    · rw [(M.complex.endCone v 1).orient_eq_one {0} fun y hy hc => h1 ?_,
        (topCone x o S).orient_eq_one {A} fun y hy hc => h1 ?_]
      · rw [hlabA, Option.some_inj] at hy
        subst hy
        simp at hc
        omega
      · rw [hlabapex, Option.some_inj] at hy
        subst hy
        simp at hc
        omega
  obtain ⟨E, -, hEbase⟩ := exists_iso_of_isConeAt hP hQ l (hlabapex.trans hlabA.symm) hor
  obtain ⟨R, hR⟩ := exists_iso_reverse_topCone_botCone x o S hi
  -- the isomorphisms of the halves and what they do on the link
  have hbase : ∀ (z : (M.complex.link v).Space) (y : (M.complex.endCone v 1).Space),
      y.1 = markPoint (· + 1) V z.1 → (E.toHomeomorph y).1 = (e.toHomeomorph z).1 ∧
        (E.toHomeomorph y).1 A = 0 := fun z y hy => by
    obtain ⟨q, hq, hlq⟩ := hl z
    have := hEbase q y (hy.trans hq.symm)
    exact ⟨this.trans hlq, this ▸ (hQ.mem_points_link _).2⟩
  have hfix : ∀ {K Q : StratifiedComplex D.Label 1} (g : ℕ → ℕ) (a : Iso K Q),
      a.Fixes (M.complex.link v).faces g (· + 1) → ∀ z : (M.complex.link v).Space, ∃ y : K.Space,
        y.1 = markPoint g V z.1 ∧ (a.toHomeomorph y).1 = markPoint (· + 1) V z.1 :=
      fun {K Q} g a ha z => by
    have hsub : (M.complex.link v).support z.1 ⊆ V := filter_subset _ _
    have hz : ∀ p ∈ V, p ∉ (M.complex.link v).support z.1 → z.1 p = 0 := fun p _ hp =>
      eq_zero_of_support_subset z subset_rfl hp
    obtain ⟨y, hy, hy'⟩ := ha _ z.2.2.2.1 z.1 z.2.1 (sum_eq_one _ z hsub subset_rfl)
    exact ⟨y, hy.trans (markPoint_eq_of_subset hsub hz).symm,
      hy'.trans (markPoint_eq_of_subset hsub hz).symm⟩
  rw [endCone_neg_one] at e₁
  obtain ⟨a₁, ha₁⟩ := e₁
  obtain ⟨a₂, ha₂⟩ := e₂
  let E₁ : Iso K₁ (botCone x o S) := (a₁.trans E.reverse).trans R
  let E₂ : Iso K₂ (topCone x o S) := a₂.trans E
  have hE₁ : ∀ z : (M.complex.link v).Space, ∃ y : K₁.Space,
      y.1 = markPoint f V z.1 ∧ (E₁.toHomeomorph y).1 = (e.toHomeomorph z).1 := fun z => by
    obtain ⟨y, hy, hy'⟩ := hfix f a₁ ha₁ z
    have h := hbase z (a₁.toHomeomorph y) hy'
    exact ⟨y, hy, (hR (E.toHomeomorph (a₁.toHomeomorph y)) h.2).trans h.1⟩
  have hE₂ : ∀ z : (M.complex.link v).Space, ∃ y : K₂.Space,
      y.1 = markPoint f V z.1 ∧ (E₂.toHomeomorph y).1 = (e.toHomeomorph z).1 := fun z => by
    obtain ⟨y, hy, hy'⟩ := hfix f a₂ ha₂ z
    exact ⟨y, hy, (hbase z (a₂.toHomeomorph y) hy').1⟩
  have agree : ∀ (y : K₁.Space) (y' : K₂.Space), y.1 = y'.1 →
      (E₁.toHomeomorph y).1 = (E₂.toHomeomorph y').1 := fun y y' hyy => by
    set s := K₁.support y.1
    have hs' : s ∈ K₂.faces := by
      have : s = K₂.support y'.1 := by
        ext p
        rw [← ne_zero_iff_mem_support y, ← ne_zero_iff_mem_support y', hyy]
      exact this ▸ y'.2.2.2.1
    obtain ⟨t, ht, hts⟩ := hcap s y.2.2.2.1 hs'
    choose! σ hσ using fun p (hp : p ∈ s) => mem_image.1 (hts.symm ▸ hp)
    let t' := s.image σ
    have ht's : t'.image f = s := by
      rw [image_image]
      exact (image_congr fun p hp => (hσ p hp).2).trans image_id
    have hinj : Set.InjOn f t' := fun p hp q hq h => by
      obtain ⟨p', hp', rfl⟩ := mem_image.1 (mem_coe.1 hp)
      obtain ⟨q', hq', rfl⟩ := mem_image.1 (mem_coe.1 hq)
      rw [(hσ p' hp').2, (hσ q' hq').2] at h
      rw [h]
    have ht' : t' ∈ (M.complex.link v).faces := (M.complex.link v).isSome_of_subset ht
      (image_subset_iff.2 fun p hp => (hσ p hp).1)
      ((nonempty_of_mem_faces y.2.2.2.1).image σ)
    obtain ⟨hy, hsum⟩ := eq_markPoint_of_support y (t := t') (ht's ▸ y.2.2.2.1) ht's.ge hinj
    let z : (M.complex.link v).Space := ⟨fun p => if p ∈ t' then y.1 (f p) else 0,
      mem_points_of_mem_faces ht' (fun p => by split_ifs; exacts [y.2.1 _, le_rfl])
        (fun p hp => if_neg hp) ((sum_congr rfl fun p hp => if_pos hp).trans hsum)⟩
    have hz : markPoint f V z.1 = y.1 := by
      rw [markPoint_eq_of_subset (subset_vertexFinset ht') fun p _ hp => if_neg hp]
      conv_rhs => rw [hy]
      exact funext fun _ => sum_congr rfl fun p hp => if_pos (mem_filter.1 hp).1
    obtain ⟨y₁, hy₁, hE₁y⟩ := hE₁ z
    obtain ⟨y₂, hy₂, hE₂y⟩ := hE₂ z
    obtain rfl : y₁ = y := Subtype.ext (hy₁.trans hz)
    obtain rfl : y₂ = y' := Subtype.ext (hy₂.trans (hz.trans hyy))
    exact hE₁y.trans hE₂y.symm
  have agree' : ∀ (y : (botCone x o S).Space) (y' : (topCone x o S).Space), y.1 = y'.1 →
      (E₁.toHomeomorph.symm y).1 = (E₂.toHomeomorph.symm y').1 := fun y y' hyy => by
    have hA : A ∉ (topCone x o S).support y'.1 := by
      rw [← ne_zero_iff_mem_support y', ← hyy, ne_zero_iff_mem_support y]
      exact (mem_faces_restrict.1 y.2.2.2.1).2
    have hmem : y'.1 ∈ (joinSphere 2 x o S).points := by
      rw [← link_topCone x o S hi]
      exact mem_points_of_mem_faces (mem_faces_link.2 ⟨hA, nonempty_of_mem_faces y'.2.2.2.1,
        hQ.insert_mem _ y'.2.2.2.1⟩) y'.2.1 (fun _ hv => eq_zero_of_support_subset y' subset_rfl hv)
        (sum_eq_one _ y' (filter_subset _ _) subset_rfl)
    obtain ⟨z, hz⟩ : ∃ z, e.toHomeomorph z = ⟨y'.1, hmem⟩ := e.toHomeomorph.surjective _
    obtain ⟨y₁, hy₁, hE₁y⟩ := hE₁ z
    obtain ⟨y₂, hy₂, hE₂y⟩ := hE₂ z
    rw [hz] at hE₁y hE₂y
    rw [show E₁.toHomeomorph.symm y = y₁ from
        E₁.toHomeomorph.symm_apply_eq.2 (Subtype.ext (hyy.trans hE₁y.symm)),
      show E₂.toHomeomorph.symm y' = y₂ from
        E₂.toHomeomorph.symm_apply_eq.2 (Subtype.ext hE₂y.symm), hy₁, hy₂]
  obtain ⟨Φ, -⟩ := exists_iso_of_cover h₁ h₂ (sub_restrict _ _ _) (sub_restrict _ _ _) E₁ E₂ hcov
    (fun u hu => (faces_subset_topCone_union_botCone x o S hu).symm) agree agree'
  exact ⟨Φ⟩

end DefectTQFT

end
