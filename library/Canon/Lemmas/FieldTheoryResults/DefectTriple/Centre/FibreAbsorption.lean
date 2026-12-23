/-
Surjections to larger families, and the absorption of all points into one.
-/
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.FibreStages

/-!
# The reflection onto surjections that forget a point or keep two

Under a family with two points or more an arrow factors through its image, and a surjection onto
one point that forgets nothing, the absorption of all algebra colours in the module colour,
factors through absorbing all but the outermost one.  So the surjections that forget a point or
have a target with two points or more are reflective (Lurie, *Higher algebra*, 4.2.2).

## Main results

* `FieldTheoryResults.DefectTriple.LetterFibre.exists_absorption`: the factorisation of an absorption.
* `LetterFibre.hasReflections_isGoodPart`.
-/

universe u

open CategoryTheory Opposite InfinityCat InfinityCat.KanExtension InfinityCat.Reflective

noncomputable section

namespace FieldTheoryResults.DefectTriple.LetterFibre

variable {S : Letters.{u}} {x y z : LetterFibre S}

/-- A surjection that forgets a point, or has a target with two points or more. -/
def IsGoodHom (f : x ⟶ y) : Prop :=
  IsSurjHom f ∧ (Kills f ∨ 2 ≤ memberCount y)

/-- Composites with a morphism that forgets a point forget it. -/
theorem Kills.comp {f : x ⟶ y} (hf : Kills f) (g : y ⟶ z) : Kills (f ≫ g) := by
  obtain ⟨i, hi⟩ := hf
  refine ⟨i, fun t ht => ?_⟩
  obtain ⟨s, hs⟩ := exists_mem_of_mem_comp f g ht
  exact hi s hs

/-- A part has no more points. -/
theorem memberCount_part_le (x : LetterFibre S) (pr : Pts x → Prop) :
    memberCount (part x pr) ≤ memberCount x :=
  (isInertHom_toPart x pr).isSurjHom.memberCount_le

/-- **An absorption of all points factors through absorbing all but the outermost.**  The
surjections that forget a point or have two points or more in the target factor uniquely through
the latter. -/
theorem exists_absorption (hx : 2 ≤ memberCount x) (e : x ⟶ y)
    (hk : ¬ Kills e) (hy : memberCount y ≤ 1) :
    ∃ (c : LetterFibre S) (ψ : x ⟶ c) (act : c ⟶ y), IsSmallFibre c ∧ IsGoodHom ψ ∧
      ψ ≫ act = e ∧ ∀ ⦃z⦄ (e' : x ⟶ z) (m : z ⟶ y), IsGoodHom e' → e' ≫ m = e →
        ∃! n : z ⟶ c, e' ≫ n = ψ ∧ n ≫ act = m := by
  classical
  have hyS : Subsingleton (Pts y) :=
    Fintype.card_le_one_iff_subsingleton.1 ((card_pts y).trans_le hy)
  have hne : Nonempty (Pts x) := Fintype.card_pos_iff.1 (by rw [card_pts]; omega)
  obtain ⟨t, -⟩ : ∃ t : Pts y, True := by
    obtain ⟨i⟩ := hne
    by_contra hno
    exact hk ⟨i, fun t => absurd ⟨t, trivial⟩ hno⟩
  have hall : ∀ i, i ∈ fibreList e t := fun i => by
    by_contra hi
    exact hk ⟨i, fun t' => Subsingleton.elim t t' ▸ hi⟩
  -- the point of the target is a module colour
  have ht : letterOf y t = none := by
    by_contra hl
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 hl
    have : Subsingleton (Pts x) := ⟨fun i j => eq_of_letterOf x
      (letterOf_of_mem_fibreList e (hall i) hl) (letterOf_of_mem_fibreList e (hall j) hl)⟩
    have := Fintype.card_le_one_iff_subsingleton.2 this
    rw [card_pts] at this
    omega
  obtain ⟨w, s, hw, hls, hlw⟩ := exists_fibreList_eq e ht
  obtain ⟨w₁, w', rfl⟩ : ∃ w₁ w', w = w₁ :: w' := by
    rcases w with _ | ⟨a, w⟩
    · have : Subsingleton (Pts x) := ⟨fun i j => by
        have hi := hw ▸ hall i
        have hj := hw ▸ hall j
        simp only [List.nil_append, List.mem_singleton] at hi hj
        rw [hi, hj]⟩
      have := Fintype.card_le_one_iff_subsingleton.2 this
      rw [card_pts] at this
      omega
    · exact ⟨a, w, rfl⟩
  have hw₁ : letterOf x w₁ ≠ none := hlw w₁ List.mem_cons_self
  have hne₁ : s ≠ w₁ := fun h => hw₁ (h ▸ hls)
  let pr : Pts x → Prop := fun i => i = w₁ ∨ i = s
  let c := part x pr
  let j₁ : Pts c := (partEquiv x pr).symm ⟨w₁, Or.inl rfl⟩
  let jₛ : Pts c := (partEquiv x pr).symm ⟨s, Or.inr rfl⟩
  have hj₁ : (partEquiv x pr j₁).1 = w₁ := by simp only [j₁, Equiv.apply_symm_apply]
  have hjₛ : (partEquiv x pr jₛ).1 = s := by simp only [jₛ, Equiv.apply_symm_apply]
  have hcases : ∀ j, j = j₁ ∨ j = jₛ := fun j => by
    rcases (partEquiv x pr j).2 with h | h
    · exact Or.inl ((partEquiv x pr).injective (Subtype.ext (h.trans hj₁.symm)))
    · exact Or.inr ((partEquiv x pr).injective (Subtype.ext (h.trans hjₛ.symm)))
  have hj : jₛ ≠ j₁ := fun h => hne₁ (by rw [← hjₛ, h, hj₁])
  have hl₁ : letterOf c j₁ = letterOf x w₁ := (letterOf_part x pr j₁).trans (by rw [hj₁])
  have hlₛ : letterOf c jₛ = none := (letterOf_part x pr jₛ).trans (by rw [hjₛ, hls])
  have hnd : (w₁ :: w' ++ [s]).Nodup := hw ▸ nodup_fibreList e t
  rw [List.cons_append, List.nodup_cons] at hnd
  -- absorbing all but the outermost
  let P : Pts c → List (Pts x) := fun j => if j = j₁ then [w₁] else w' ++ [s]
  have hP₁ : P j₁ = [w₁] := if_pos rfl
  have hPₛ : P jₛ = w' ++ [s] := if_neg hj
  let ψ : x ⟶ c := homOfFibres P
    (fun j => by
      rcases hcases j with rfl | rfl
      · rw [hP₁]; exact List.nodup_singleton _
      · rw [hPₛ]; exact hnd.2)
    (fun {i j j'} h h' => by
      rcases hcases j with rfl | rfl <;> rcases hcases j' with rfl | rfl
      · rfl
      · rw [hP₁, List.mem_singleton] at h
        rw [hPₛ, h] at h'
        exact absurd h' hnd.1
      · rw [hP₁, List.mem_singleton] at h'
        rw [hPₛ, h'] at h
        exact absurd h hnd.1
      · rfl)
    (fun {i j} h l hl => by
      rcases hcases j with rfl | rfl
      · rw [hP₁, List.mem_singleton] at h
        exact h ▸ (hl₁.symm.trans hl)
      · exact absurd (hlₛ.symm.trans hl).symm (Option.some_ne_none l))
    (fun j hjl => by
      rcases hcases j with rfl | rfl
      · exact absurd (hl₁.symm.trans hjl) hw₁
      · exact ⟨w', s, hPₛ, hls, fun i hi => hlw i (List.mem_cons_of_mem _ hi)⟩)
  let act : c ⟶ y := homOfFibres (fun _ => [j₁, jₛ])
    (fun _ => by simpa using hj.symm)
    (fun _ _ => Subsingleton.elim _ _)
    (fun {i t'} _ l hl => absurd ((Subsingleton.elim t' t ▸ ht).symm.trans hl).symm
      (Option.some_ne_none l))
    (fun _ _ => ⟨[j₁], jₛ, rfl, hlₛ, fun i hi => by
      rw [List.mem_singleton.1 hi, hl₁]
      exact hw₁⟩)
  have hψ : ψ ≫ act = e := hom_ext fun t' => by
    rw [Subsingleton.elim t' t, hw, fibreList_comp]
    change [j₁, jₛ].flatMap P = _
    rw [List.flatMap_cons, List.flatMap_singleton, hP₁, hPₛ]
    rfl
  have hsmall : IsSmallFibre c := fun i j hij => by
    rcases hcases i with rfl | rfl <;> rcases hcases j with rfl | rfl
    · rfl
    · exact absurd (hij.2 hlₛ) (hl₁ ▸ hw₁)
    · exact absurd (hij.1 hlₛ) (hl₁ ▸ hw₁)
    · rfl
  have hgood : IsGoodHom ψ := by
    refine ⟨fun j => ?_, Or.inr ?_⟩
    · change P j ≠ []
      rcases hcases j with rfl | rfl
      · rw [hP₁]; exact List.cons_ne_nil _ _
      · rw [hPₛ]; simp
    · rw [← card_pts]
      exact Fintype.one_lt_card_iff.2 ⟨jₛ, j₁, hj⟩
  refine ⟨c, ψ, act, hsmall, hgood, hψ, fun z e' m he' hm => ?_⟩
  obtain ⟨u, m', hu, hm'l, hlu⟩ := exists_fibreList_eq m ht
  have hzall : ∀ r, r ∈ fibreList m t := fun r => by
    obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (he'.1 r)
    have h := hall i
    rw [← hm, fibreList_comp, List.mem_flatMap] at h
    obtain ⟨r', hr', hir'⟩ := h
    exact eq_of_mem_fibreList e' hi hir' ▸ hr'
  have hz : 2 ≤ memberCount z := he'.2.resolve_left fun h => hk (hm ▸ h.comp m)
  obtain ⟨u₁, u', rfl⟩ : ∃ u₁ u', u = u₁ :: u' := by
    rcases u with _ | ⟨a, u⟩
    · have : Subsingleton (Pts z) := ⟨fun i j => by
        have hi := hu ▸ hzall i
        have hj := hu ▸ hzall j
        simp only [List.nil_append, List.mem_singleton] at hi hj
        rw [hi, hj]⟩
      have := Fintype.card_le_one_iff_subsingleton.2 this
      rw [card_pts] at this
      omega
    · exact ⟨a, u, rfl⟩
  obtain ⟨l₁, hl₁'⟩ := Option.ne_none_iff_exists'.1 (hlu u₁ List.mem_cons_self)
  obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (he'.1 u₁)
  have he₁ := fibreList_eq_of_mem e' hi hl₁'
  have hlist := hw
  rw [← hm, fibreList_comp, hu, List.cons_append, List.flatMap_cons, he₁, List.cons_append,
    List.nil_append] at hlist
  obtain ⟨rfl, hrest⟩ := List.cons.inj hlist
  have hwl : letterOf x i = some l₁ := letterOf_of_mem_fibreList e' hi hl₁'
  have hndu : (u₁ :: u' ++ [m']).Nodup := hu ▸ nodup_fibreList m t
  rw [List.cons_append, List.nodup_cons] at hndu
  let N : Pts c → List (Pts z) := fun j => if j = j₁ then [u₁] else u' ++ [m']
  have hN₁ : N j₁ = [u₁] := if_pos rfl
  have hNₛ : N jₛ = u' ++ [m'] := if_neg hj
  let n : z ⟶ c := homOfFibres N
    (fun j => by
      rcases hcases j with rfl | rfl
      · rw [hN₁]; exact List.nodup_singleton _
      · rw [hNₛ]; exact hndu.2)
    (fun {i j j'} h h' => by
      rcases hcases j with rfl | rfl <;> rcases hcases j' with rfl | rfl
      · rfl
      · rw [hN₁, List.mem_singleton] at h
        rw [hNₛ, h] at h'
        exact absurd h' hndu.1
      · rw [hN₁, List.mem_singleton] at h'
        rw [hNₛ, h'] at h
        exact absurd h hndu.1
      · rfl)
    (fun {r j} h l hl => by
      rcases hcases j with rfl | rfl
      · rw [hN₁, List.mem_singleton] at h
        rw [h, hl₁', ← hwl, ← hl₁, hl]
      · exact absurd (hlₛ.symm.trans hl).symm (Option.some_ne_none l))
    (fun j hjl => by
      rcases hcases j with rfl | rfl
      · exact absurd (hl₁.symm.trans hjl) hw₁
      · exact ⟨u', m', hNₛ, hm'l, fun r hr => hlu r (List.mem_cons_of_mem _ hr)⟩)
  refine ⟨n, ⟨hom_ext fun j => ?_, hom_ext fun t' => ?_⟩, fun n' hn' => hom_ext fun j => ?_⟩
  · rw [fibreList_comp]
    change (N j).flatMap _ = P j
    rcases hcases j with rfl | rfl
    · rw [hN₁, hP₁, List.flatMap_singleton, he₁]
    · rw [hNₛ, hPₛ]
      exact hrest
  · rw [Subsingleton.elim t' t, hu, fibreList_comp]
    change [j₁, jₛ].flatMap N = _
    rw [List.flatMap_cons, List.flatMap_singleton, hN₁, hNₛ]
    rfl
  · obtain ⟨h₁, h₂⟩ := hn'
    have hnon : fibreList n' j₁ ≠ [] := fun h0 => by
      have := congrArg (fibreList · j₁) h₁
      rw [fibreList_comp, h0] at this
      exact List.cons_ne_nil _ _ ((this.trans hP₁).symm)
    obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hnon
    have h' := fibreList_eq_of_mem n' hr (hl₁.trans hwl)
    have h2 := congrArg (fibreList · t) h₂
    rw [fibreList_comp, hu] at h2
    change [j₁, jₛ].flatMap (fibreList n') = _ at h2
    rw [List.flatMap_cons, List.flatMap_singleton, h', List.singleton_append] at h2
    obtain ⟨rfl, h3⟩ := List.cons.inj h2
    rcases hcases j with rfl | rfl
    · exact h'.trans hN₁.symm
    · exact h3.trans hNₛ.symm

variable {p : ℕ}

/-- The surjections that forget a point or keep two. -/
abbrev IsGoodPart (b : Stage S p) : ObjectProperty (StageBelow b) :=
  fun e => IsGoodHom (arrow e)

/-- **The surjections that forget a point or keep two are reflective.** -/
theorem hasReflections_isGoodPart (b : Stage S p) (hb : 2 ≤ memberCount b.obj) :
    HasReflections (IsGoodPart b) := by
  intro e _
  let pr : Pts (target e) → Prop := fun t => fibreList (arrow e) t ≠ []
  have hpr : ∀ t, letterOf (target e) t = none → pr t := fun t ht => by
    obtain ⟨l, s, h, -⟩ := exists_fibreList_eq (arrow e) ht
    simp [pr, h]
  obtain ⟨e₀, he₀, huniq⟩ := existsUnique_fac_ofPart hpr (arrow e) fun t ht => not_not.1 ht
  have hs₀ : IsSurjHom e₀ := fun j h => (partEquiv (target e) pr j).2 (by
    have := congrArg (fibreList · (partEquiv (target e) pr j).1) he₀
    rw [fibreList_comp, fibreList_ofPart_apply, List.flatMap_singleton, h] at this
    exact this.symm)
  have hmem : IsSmallFibre (part (target e) pr) ∨ memberCount (part (target e) pr) < p :=
    (target_mem e).imp (fun h => h.part pr) fun h => (memberCount_part_le _ _).trans_lt h
  -- a good object over the given one maps to its image
  have hfac : ∀ {e' : StageBelow b}, IsGoodPart b e' → ∀ k : e ⟶ e', ∃ m,
      arrow e' ≫ m = e₀ ∧ m ≫ ofPart (target e) pr hpr = belowArrow k ∧
        ∀ m', m' ≫ ofPart (target e) pr hpr = belowArrow k → m' = m := fun {e'} he' k => by
    obtain ⟨m, hm, hmu⟩ := existsUnique_fac_ofPart hpr (belowArrow k) fun t ht => by
      by_contra hne
      obtain ⟨r, hr⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (he'.1 r)
      refine List.ne_nil_of_mem (a := i) ?_ (not_not.1 ht)
      rw [← belowArrow_comm k, fibreList_comp, List.mem_flatMap]
      exact ⟨r, hr, hi⟩
    exact ⟨m, huniq _ ((Category.assoc _ _ _).trans
      ((congrArg (arrow e' ≫ ·) hm).trans (belowArrow_comm k))), hm, hmu⟩
  by_cases hgood : IsGoodHom e₀
  · let z := mkBelow b hmem e₀
    refine ⟨z, belowHom (e' := z) (ofPart (target e) pr hpr) he₀, hgood, fun {e'} he' k => ?_⟩
    obtain ⟨m, hm, hm', hmu⟩ := hfac he' k
    refine ⟨belowHom (e := z) m hm, belowHom_ext hm', fun n hn => belowHom_ext (hmu _ ?_)⟩
    exact congrArg belowArrow hn
  · simp only [IsGoodHom, hs₀, true_and, not_or, not_le] at hgood
    obtain ⟨c, ψ, act, hc, hψ, hψa, huni⟩ :=
      exists_absorption hb e₀ hgood.1 (Nat.le_of_lt_succ hgood.2)
    let z := mkBelow b (Or.inl hc) ψ
    refine ⟨z, belowHom (e' := z) (act ≫ ofPart (target e) pr hpr) ?_, hψ, fun {e'} he' k => ?_⟩
    · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hψa).trans he₀)
    obtain ⟨m, hm, hm', hmu⟩ := hfac he' k
    obtain ⟨n, ⟨hn, hn'⟩, hnu⟩ := huni (arrow e') m he' hm
    refine ⟨belowHom (e := z) n hn, belowHom_ext ?_, fun n' hn'' => belowHom_ext ?_⟩
    · exact (Category.assoc n act (ofPart (target e) pr hpr)).symm.trans
        ((congrArg (· ≫ _) hn').trans hm')
    · exact hnu (belowArrow n') ⟨belowArrow_comm n', hmu _
        ((Category.assoc _ act (ofPart (target e) pr hpr)).trans (congrArg belowArrow hn''))⟩

end FieldTheoryResults.DefectTriple.LetterFibre

end
