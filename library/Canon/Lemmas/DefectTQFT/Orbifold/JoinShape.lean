import Canon.Lemmas.DefectTQFT.Bord.IsoComp
import Canon.Lemmas.DefectTQFT.Bord.SphereCone
import Canon.Lemmas.SimplicialComplex.Pachner.SphereFaces
import Canon.Lemmas.DefectTQFT.Orbifold.CycleSigns

/-!
# The shape of a join with a combinatorial sphere

A join whose plain part is a combinatorial sphere, with signs on its facets that come from a
cycle, is the standard join of a sphere of the stratum with the transverse sphere, for one sign
that follows the signs of the facets.

Everything here serves the proof that the orbifold of a defect theory is a closed theory.

## Main results

* `DefectTQFT.StratifiedComplex.exists_iso_joinPlain_rename`: renaming the plain part.
* `DefectTQFT.StratifiedComplex.exists_equivalent_joinSphere`: the shape.
-/

noncomputable section

open Finset Pachner

namespace DefectTQFT

universe u

/-- Signs scaled by a global sign. -/
theorem natSign_mul (e : ℤˣ) (σ : Finset ℕ → ℤˣ) (l : List ℕ) :
    natSign (fun F => e * σ F) l = e * natSign σ l :=
  mul_assoc e _ _

/-- Signs pulled back along an injection. -/
theorem IsCycleSigns.comap {d : ℕ} {P : Set (Finset ℕ)} {σ : Finset ℕ → ℤˣ}
    {ω : (Fin (d + 1) → ℕ) → ℤ} (h : IsCycleSigns d P σ ω) {g : ℕ → ℕ}
    (hg : Function.Injective g) (hP : ∀ t ∈ P, (t : Set ℕ) ⊆ Set.range g) :
    IsCycleSigns d {t | t.image g ∈ P} (fun F => σ (F.image g) * relabelSign g F)
      (fun f => ω (g ∘ f)) where
  mem_of_ne_zero f hf := by
    obtain ⟨hi, hm⟩ := h.mem_of_ne_zero _ hf
    exact ⟨hi.of_comp, by rwa [Set.mem_ofPred_eq, image_image]⟩
  finite := h.finite.preimage (hg.comp_left).injOn
  alternating f τ := h.alternating (g ∘ f) τ
  boundary f := by
    have hcomp : ∀ x, g ∘ Fin.cons x f = Fin.cons (g x) (g ∘ f) := fun x => Fin.comp_cons g x f
    simp only [hcomp]
    have hb := h.boundary (g ∘ f)
    rw [← finsum_mem_univ, ← finsum_mem_inter_support] at hb
    rw [← finsum_mem_range (f := fun y => ω (Fin.cons y (g ∘ f))) hg, ← finsum_mem_inter_support]
    refine (finsum_mem_congr (Set.ext fun y => ?_) fun _ _ => rfl).trans hb
    refine ⟨fun hy => ⟨trivial, hy.2⟩, fun hy => ⟨?_, hy.2⟩⟩
    obtain ⟨-, hm⟩ := h.mem_of_ne_zero _ hy.2
    exact hP _ hm (mem_coe.2 (mem_image.2 ⟨0, mem_univ _, by simp⟩))
  natSign_eq f hf hm := by
    have := h.natSign_eq (g ∘ f) (hg.comp hf) (by rwa [← image_image])
    rw [← this]
    congr 1
    rw [natSign, natSign, ← List.map_ofFn, neg_one_pow_inversions_map
      (List.nodup_ofFn.2 hf) hg.injOn,
      show (List.map g (List.ofFn f)).toFinset = univ.image (g ∘ f) by
        rw [List.map_ofFn, toFinset_ofFn],
      toFinset_ofFn, image_image]
    ac_rfl

namespace StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {x : Σ i, L i}
  {S : StratifiedComplex L (x.1 + 1)}

/-- A renaming of the plain part, as a renaming of the vertices of a join. -/
def evenRename (f : ℕ → ℕ) (v : ℕ) : ℕ := if v % 2 = 0 then 2 * f (v / 2) else v

theorem evenRename_two_mul (f : ℕ → ℕ) (v : ℕ) : evenRename f (2 * v) = 2 * f v := by
  simp [evenRename]

theorem evenRename_odd (f : ℕ → ℕ) (v : ℕ) : evenRename f (2 * v + 1) = 2 * v + 1 := by
  simp [evenRename, Nat.add_mod]

theorem evenPart_image_evenRename (f : ℕ → ℕ) (u : Finset ℕ) :
    evenPart (u.image (evenRename f)) = (evenPart u).image f := by
  ext v
  simp only [mem_evenPart, mem_image]
  constructor
  · rintro ⟨w, hw, e⟩
    rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
    · exact ⟨k, hw, by rw [evenRename_two_mul] at e; omega⟩
    · rw [evenRename_odd] at e; omega
  · rintro ⟨k, hk, rfl⟩
    exact ⟨2 * k, hk, evenRename_two_mul f k⟩

theorem oddPart_image_evenRename (f : ℕ → ℕ) (u : Finset ℕ) :
    oddPart (u.image (evenRename f)) = oddPart u := by
  ext v
  simp only [mem_oddPart, mem_image]
  refine ⟨?_, fun h => ⟨_, h, evenRename_odd f v⟩⟩
  rintro ⟨w, hw, e⟩
  rcases Nat.even_or_odd' w with ⟨k, rfl | rfl⟩
  · rw [evenRename_two_mul] at e; omega
  · rw [evenRename_odd] at e; rwa [show v = k by omega]

/-- The orientation at a top simplex of a join. -/
theorem orient_joinPlain {P : Set (Finset ℕ)} {hP : IsFiniteComplex P} {σ : Finset ℕ → ℤˣ}
    {u : Finset ℕ} (hu : (joinPlain c x P hP σ S).IsTop u) :
    (joinPlain c x P hP σ S).orient u =
      σ (evenPart u) * (if oddPart u = ∅ then 1 else -(S.orient (oddPart u))) *
        shuffleSign ((oddPart u).image (2 * · + 1)) ((evenPart u).image (2 * ·)) :=
  if_pos hu

/-- Doubling keeps the order. -/
theorem relabelSign_two_mul (s : Finset ℕ) : relabelSign (2 * ·) s = 1 := by
  rw [relabelSign, filter_eq_empty_iff.2 fun p _ hp => by have := hp.1; have := hp.2; omega]
  rfl

/-- A renaming of the plain part that keeps the signs of the facets is an isomorphism of joins. -/
theorem exists_iso_joinPlain_rename {P : Set (Finset ℕ)} (hP : IsFiniteComplex P) {f : ℕ → ℕ}
    (hf : Function.Injective f) (hP' : IsFiniteComplex (Pachner.rename f P))
    {σ σ' : Finset ℕ → ℤˣ}
    (hσ : ∀ F ∈ P, F.card + c = x.1 + 1 → σ' (F.image f) = σ F * relabelSign f F) :
    Equivalent (joinPlain c x P hP σ S) (joinPlain c x (Pachner.rename f P) hP' σ' S) := by
  classical
  set J := joinPlain c x P hP σ S with hJ
  set J' := joinPlain c x (Pachner.rename f P) hP' σ' S with hJ'
  set g := evenRename f with hgdef
  have hg : Function.Injective g := fun v w e => by
    rcases Nat.even_or_odd' v with ⟨a, rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' w with ⟨b, rfl | rfl⟩ <;>
      simp only [hgdef, evenRename_two_mul, evenRename_odd] at e
    · rw [hf (by omega : f a = f b)]
    all_goals omega
  have hfaces : ∀ t, t ∈ J'.faces → ∃ s ∈ J.faces, s.image g = t := by
    intro t ht
    obtain ⟨hne, ⟨e, he, hte⟩, hle, hodd⟩ := mem_faces_joinPlain.1 ht
    simp only at hte
    refine ⟨e.image (2 * ·) ∪ (oddPart t).image (2 * · + 1), ?_, ?_⟩
    · have hev : evenPart (e.image (2 * ·) ∪ (oddPart t).image (2 * · + 1)) = e := by
        ext v; simp [mem_evenPart, mem_image]; omega
      have hod : oddPart (e.image (2 * ·) ∪ (oddPart t).image (2 * · + 1)) = oddPart t := by
        ext v; simp [mem_oddPart, mem_image]; omega
      refine mem_faces_joinPlain.2 ⟨?_, by rwa [hev], ?_, by rwa [hod]⟩
      · intro h0
        rw [h0] at hev hod
        refine hne (subset_empty.1 ((subset_of_parts subset_rfl subset_rfl).trans ?_))
        rw [← hte, ← hev, ← hod]
        simp [evenPart, oddPart]
      · rw [hev, ← card_image_of_injective e hf, hte]; exact hle
    · rw [image_union, image_image, image_image,
        show g ∘ (2 * ·) = (2 * ·) ∘ f from funext (evenRename_two_mul f),
        show g ∘ (2 * · + 1) = (2 * · + 1) from funext (evenRename_odd f), ← image_image, hte,
        image_evenPart, image_oddPart]
      ext v
      simp only [mem_union, mem_filter]
      rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
  have hlab : ∀ s ∈ J.faces, J'.label (s.image g) = J.label s := by
    intro s hs
    obtain ⟨hne, he, hle, hodd⟩ := mem_faces_joinPlain.1 hs
    have hmem : s.image g ∈ J'.faces := mem_faces_joinPlain.2 ⟨by simpa using hne,
      by rw [evenPart_image_evenRename]; exact Set.mem_image_of_mem _ he,
      by rwa [evenPart_image_evenRename, card_image_of_injective _ hf],
      by rwa [oddPart_image_evenRename]⟩
    rw [hJ', label_joinPlain hmem, hJ, label_joinPlain hs, oddPart_image_evenRename]
  have hlabel : (J.map g).label = J'.label := by
    funext t
    by_cases ht : t ∈ (J.map g).faces
    · obtain ⟨s, hs, rfl⟩ := exists_of_mem_faces_map ht
      rw [label_map_image hg.injOn (subset_vertexFinset hs), hlab s hs]
    · by_cases ht' : t ∈ J'.faces
      · obtain ⟨s, hs, rfl⟩ := hfaces t ht'
        rw [mem_faces, label_map_image hg.injOn (subset_vertexFinset hs)] at ht
        exact absurd hs ht
      · rw [mem_faces, Option.not_isSome_iff_eq_none] at ht ht'
        rw [ht, ht']
  have heq : J.map g = J' := by
    refine StratifiedComplex.ext hlabel (funext fun t => ?_)
    by_cases ht : (J.map g).IsTop t
    · obtain ⟨s, hs, -, rfl, hcard, ho⟩ := exists_of_isTop_map hg.injOn ht
      have hsJ := card_evenPart_of_isTop hs
      obtain ⟨y, hy, hyc⟩ := ht
      have ht' : J'.IsTop (s.image g) := ⟨y, hlabel ▸ hy, hyc⟩
      rw [ho, orient_joinPlain hs, orient_joinPlain ht', evenPart_image_evenRename,
        oddPart_image_evenRename,
        hσ _ (mem_faces_joinPlain.1 hsJ.1).2.1 hsJ.2]
      set O := (oddPart s).image (2 * · + 1) with hO
      set E := (evenPart s).image (2 * ·) with hE
      have hsOE : s = O ∪ E := by
        rw [hO, hE, image_oddPart, image_evenPart]
        ext v; simp only [mem_union, mem_filter]
        rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h]
      have hd : Disjoint O E := disjoint_left.2 fun v h1 h2 => by
        simp only [hO, hE, mem_image] at h1 h2
        obtain ⟨a, -, rfl⟩ := h1
        obtain ⟨b, -, hb⟩ := h2
        omega
      have hrel : relabelSign g E = relabelSign f (evenPart s) := by
        have h1 := relabelSign_comp (f := (2 * ·)) (g := g) (s := evenPart s)
          (fun a _ b _ e => by simpa using e) hg.injOn
        have h2 := relabelSign_comp (f := f) (g := (2 * ·)) (s := evenPart s) hf.injOn
          (fun a _ b _ e => by simpa using e)
        rw [show g ∘ (2 * ·) = (2 * ·) ∘ f from funext (evenRename_two_mul f), h2,
          show relabelSign (2 * ·) ((evenPart s).image f) = 1 from relabelSign_two_mul _,
          show relabelSign (2 * ·) (evenPart s) = 1 from relabelSign_two_mul _, mul_one,
          one_mul] at h1
        exact h1.symm
      have hL : (O.sort (· ≤ ·) ++ E.sort (· ≤ ·)).Nodup :=
        List.nodup_append'.2 ⟨sort_nodup _ _, sort_nodup _ _, fun v h1 h2 =>
          disjoint_left.1 hd ((Finset.mem_sort _).1 h1) ((Finset.mem_sort _).1 h2)⟩
      have key := neg_one_pow_inversions_map (g := g) hL hg.injOn
      have hmapO : (O.sort (· ≤ ·)).map g = O.sort (· ≤ ·) := by
        refine (List.map_congr_left fun v hv => ?_).trans (List.map_id _)
        obtain ⟨a, -, rfl⟩ := mem_image.1 ((Finset.mem_sort _).1 hv)
        exact evenRename_odd f a
      have hEimg : E.image g = ((evenPart s).image f).image (2 * ·) := by
        rw [hE, image_image, image_image]
        exact image_congr fun v _ => evenRename_two_mul f v
      have hz : ∀ T : Finset ℕ, inversions (T.sort (· ≤ ·)) = 0 := fun T =>
        inversions_eq_zero (Finset.pairwise_sort _ _)
      rw [List.map_append, hmapO, inversions_append (sort_nodup _ _)
          ((sort_nodup _ _).map hg), hz, zero_add,
        inversions_append (sort_nodup _ _) (sort_nodup _ _), hz, hz, zero_add, zero_add,
        List.toFinset_append, sort_toFinset, sort_toFinset, ← hsOE, pow_add,
        neg_one_pow_inversions_map (sort_nodup _ _) hg.injOn, hz, pow_zero, one_mul,
        sort_toFinset, show ((E.sort (· ≤ ·)).map g).toFinset = E.image g by ext; simp,
        hEimg, hrel] at key
      change relabelSign f (evenPart s) * shuffleSign O (((evenPart s).image f).image (2 * ·)) =
        shuffleSign O E * relabelSign g s at key
      calc _ = σ (evenPart s) * (if oddPart s = ∅ then 1 else -S.orient (oddPart s)) *
            (shuffleSign O E * relabelSign g s) := mul_assoc _ _ _
        _ = _ := by rw [← key]; ac_rfl
    · rw [(J.map g).orient_eq_one t fun y hy h => ht ⟨y, hy, h⟩,
        J'.orient_eq_one t fun y hy h => ht ⟨y, hlabel.symm ▸ hy, h⟩]
  obtain ⟨e, -⟩ := exists_iso_map (P := J) hg.injOn
  exact ⟨heq ▸ e⟩

/-- A join with a sphere as plain part is, for one sign that follows those of the facets, the
standard join with the transverse sphere. -/
theorem exists_equivalent_joinSphere {d : ℕ} (hk : c + (d + 1) = x.1 + 1) {P : Set (Finset ℕ)}
    (hP : IsSphere (d + 1) P) {σ : Finset ℕ → ℤˣ} {ω : (Fin (d + 1) → ℕ) → ℤ}
    (h : IsCycleSigns d P σ ω) :
    ∃ o : ℤˣ, ∀ e : ℤˣ, Equivalent (joinPlain c x P hP.isFiniteComplex (fun F => e * σ F) S)
      (joinSphere c x (e * o) S) := by
  classical
  obtain ⟨Δ, hΔ, hch⟩ := id hP
  induction hch generalizing σ ω with
  | refl =>
    have hk' : x.1 + 1 - c + 1 = d + 2 := by omega
    set g : ℕ → ℕ := fun i =>
      if hi : i < d + 2 then Δ.orderEmbOfFin hΔ ⟨i, hi⟩ else Δ.sup id + 1 + i with hg
    have hmono : StrictMono g := by
      intro a b hab
      simp only [hg]
      split_ifs with ha hb hb
      · exact (Δ.orderEmbOfFin hΔ).strictMono hab
      · have := le_sup (f := id) (Δ.orderEmbOfFin_mem hΔ ⟨a, ha⟩)
        simp only [id_eq] at this
        omega
      · omega
      · omega
    have himg : (range (d + 2)).image g = Δ := by
      refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
        simp only [hg, dif_pos (mem_range.1 hi)]
        exact orderEmbOfFin_mem _ _ _
      · rw [card_image_of_injective _ hmono.injective, card_range, hΔ]
    have hren : Pachner.rename g (boundary (range (d + 2))) = boundary Δ := by
      ext t
      refine ⟨fun ⟨s, hs, e⟩ => ?_, fun ht => ?_⟩
      · rw [← e, ← himg]
        exact (image_ssubset_image hmono.injective).2 hs
      · obtain ⟨s, -, rfl⟩ := subset_image_iff.1 (himg ▸ (show t ⊂ Δ from ht).subset)
        exact ⟨s, (image_ssubset_image hmono.injective).1 (himg.symm ▸ ht), rfl⟩
    have hrel : ∀ F, relabelSign g F = 1 := fun F => by
      rw [relabelSign, filter_eq_empty_iff.2 fun p _ hp => lt_asymm (hmono hp.1) hp.2]
      rfl
    have hc := h.comap hmono.injective fun t ht v hv => by
      obtain ⟨i, -, hi⟩ := mem_image.1 (himg.symm ▸ (show t ⊂ Δ from ht).subset (mem_coe.1 hv))
      exact ⟨i, hi⟩
    have hset : {t | t.image g ∈ boundary Δ} = boundary (range (d + 2)) := by
      ext t
      change t.image g ⊂ Δ ↔ t ⊂ range (d + 2)
      rw [← himg, image_ssubset_image hmono.injective]
    rw [hset] at hc
    obtain ⟨o, ho⟩ := hc.exists_boundary_range
    refine ⟨o, fun e => ?_⟩
    obtain ⟨i₁⟩ := exists_iso_joinPlain_rename (c := c) (x := x) (S := S)
      (isFiniteComplex_boundary (nonempty_range_iff.2 (Nat.succ_ne_zero (d + 1))))
      hmono.injective (hren ▸ hP.isFiniteComplex)
      (σ := fun F => e * o * (-1) ^ ((range (d + 2) \ F).sum id)) (σ' := fun F => e * σ F)
      (fun F hF hFc => by
        have hF' : F ⊂ range (d + 2) := hF
        obtain ⟨i, hi, rfl⟩ : ∃ i ∈ range (d + 2), F = (range (d + 2)).erase i := by
          obtain ⟨v, hv, -, he⟩ := exists_erase_of_mem_boundary (d := d + 1) (card_range _) hF
          exact ⟨v, hv, he (by omega)⟩
        have := ho i (mem_range.1 hi)
        rw [hrel, mul_one] at this ⊢
        rw [this, sdiff_erase_self hi, sum_singleton, id_eq, mul_assoc])
    have key : ∀ m, m = d + 2 → ∀ hm : IsFiniteComplex (boundary (range m)),
        Equivalent (joinPlain c x (boundary Δ) hP.isFiniteComplex (fun F => e * σ F) S)
          (joinPlain c x (boundary (range m)) hm
            (fun F => e * o * (-1) ^ ((range m \ F).sum id)) S) := by
      rintro m rfl hm
      simp only [hren] at i₁
      exact ⟨i₁.symm⟩
    rw [← joinPlain_boundary c x (e * o) S]
    exact key _ hk' _
  | @tail K M hch hstep ih =>
    have hK : IsSphere (d + 1) K := ⟨Δ, hΔ, hch⟩
    obtain ⟨hfin, ⟨A, Q, hAQ, hadm, rfl⟩ | ⟨π, rfl⟩⟩ := hstep
    · have hfin' := hfin.exchange hAQ.nonempty_left Q
      have hadm' : IsAdmissible (some (d + 1)) (Pachner.exchange K A Q) Q A := fun D hD =>
        ⟨(add_comm _ _).trans (hadm D hD).1, fun w hQw hAw hm => (hadm D hD).2 w hAw hQw
          ((hAQ.union_mem_exchange_iff_of_disjoint hfin hAw hQw).1 hm)⟩
      obtain ⟨σ₀, ω₀, h₀, hex⟩ := h.exists_exchange hfin' (hAQ.symm hfin) hadm'
      have key : ∀ (N : Set (Finset ℕ)) (hN : IsFiniteComplex N),
          Pachner.exchange (Pachner.exchange K A Q) Q A = N → IsCycleSigns d N σ₀ ω₀ →
          ∀ e : ℤˣ, Equivalent (joinPlain c x (Pachner.exchange K A Q) hfin' (fun F => e * σ F) S)
            (joinPlain c x N hN (fun F => e * σ₀ F) S) := by
        rintro N hN rfl - e
        have hle : ∀ t ∈ Pachner.exchange K A Q, t.card + c ≤ x.1 + 1 := fun t ht => by
          have := hP.card_le ht; omega
        have hle' : ∀ t ∈ Pachner.exchange (Pachner.exchange K A Q) Q A, t.card + c ≤ x.1 + 1 :=
          fun t ht => by
          rw [hAQ.exchange_exchange hfin] at ht
          have := hK.card_le ht; omega
        obtain ⟨i, -⟩ := exists_iso_joinPlain_exchange (S := S) hfin' (hAQ.symm hfin) hN hle hle'
          (σ := fun F => e * σ F) (σ' := fun F => e * σ₀ F) (by
          rw [show x.1 + 1 - c = d + 1 by omega]
          exact ⟨fun t ht htc hA => congrArg (e * ·) (hex.1 t ht htc hA),
            fun a q l h1 h2 h3 h4 h5 h6 h7 h8 => by
            rw [natSign_mul, natSign_mul, hex.2 a q l h1 h2 h3 h4 h5 h6 h7 h8]⟩)
        exact ⟨i⟩
      rw [hAQ.exchange_exchange hfin] at h₀
      obtain ⟨o, ho⟩ := ih hK h₀
      refine ⟨o, fun e => ?_⟩
      obtain ⟨i⟩ := key K hK.isFiniteComplex (hAQ.exchange_exchange hfin) h₀ e
      obtain ⟨j⟩ := ho e
      exact ⟨i.trans j⟩
    · have hc := h.comap π.injective fun t _ v _ => π.surjective v
      rw [show {t : Finset ℕ | t.image π ∈ Pachner.rename π K} = K from
        Set.ext fun t => (image_injective π.injective).mem_set_image] at hc
      obtain ⟨o, ho⟩ := ih hK hc
      refine ⟨o, fun e => ?_⟩
      obtain ⟨i⟩ := exists_iso_joinPlain_rename (c := c) (x := x) (S := S) hK.isFiniteComplex
        π.injective hP.isFiniteComplex
        (σ := fun F => e * (σ (F.image π) * relabelSign π F)) (σ' := fun F => e * σ F)
        (fun F _ _ => by
          rcases Int.units_eq_one_or (relabelSign π F) with h1 | h1 <;> simp [h1])
      obtain ⟨j⟩ := ho e
      exact ⟨i.symm.trans j⟩

end StratifiedComplex

end DefectTQFT
