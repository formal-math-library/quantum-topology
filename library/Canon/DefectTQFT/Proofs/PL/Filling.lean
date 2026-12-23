/-
Triangulated manifolds with boundary are fillings of their boundary complexes.
-/
import Canon.DefectTQFT.Proofs.PL.BoundaryFan
import Canon.DefectTQFT.Proofs.PL.SphereLink
import Canon.Lemmas.DefectTQFT.Orbifold.CappedFilling

/-!
# Triangulations as fillings

A complex with complete fans at its inner vertices and half-space fans at the vertices of its
boundary is a filling of the boundary: after capping the boundary by a cone all vertex fans are
complete, and at a boundary vertex the boundary of the link is full, as it spans a hyperplane.
Triangulations of class `C¹` of manifolds with boundary are examples.

* `DefectTQFT.isFilling_of_fans`: complexes with fans.
* `DefectTQFT.IsBoundarySet.isFilling`: triangulations of class `C¹`.
-/

open Finset Pachner
open Canon.Stellar (baseFaces)
open scoped Manifold

namespace DefectTQFT

variable {α V E : Type*} [Fintype α] [DecidableEq α] [DecidableEq V] [Infinite V]
  [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- A complex with complete fans at the vertices off `Bd`, and half-space fans at those in `Bd`
whose hyperplanes carry the faces in `Bd`, is a filling of the faces in `Bd`. -/
theorem isFilling_of_fans {L : AbstractSimplicialComplex α} {Bd : Set (Finset α)} (φ : α ↪ V)
    (hBd : ∀ ⦃t s⦄, t ∈ L.faces → t ∈ Bd → s ⊆ t → s.Nonempty → s ∈ Bd)
    {l : E →ₗ[ℝ] ℝ} (hl : l ≠ 0)
    (hin : ∀ v, {v} ∉ Bd → ∃ a : α → E,
      Set.BijOn (fun z : α → ℝ => ∑ i, z i • a i) (linkCone L v) Set.univ)
    (hbd : ∀ v, {v} ∈ Bd → ∃ a : α → E,
      Set.BijOn (fun z : α → ℝ => ∑ i, z i • a i) (linkCone L v) {w | 0 ≤ l w} ∧
      ∀ z ∈ linkCone L v,
        l (∑ i, z i • a i) = 0 ↔ insert v (univ.filter (z · ≠ 0)) ∈ Bd) :
    IsFilling (Module.finrank ℝ E)
      (rename φ {s | s ∈ baseFaces L ∧ (s = ∅ ∨ s ∈ Bd)}) (rename φ (baseFaces L)) := by
  classical
  set B : Set (Finset α) := {s | s ∈ baseFaces L ∧ (s = ∅ ∨ s ∈ Bd)}
  have hLfin := isFiniteComplex_of_isComplex (PreAbstractSimplicialComplex.isComplex_baseFaces L)
  have hBfin : IsFiniteComplex B := by
    refine ⟨⟨hLfin.empty_mem, Or.inl rfl⟩, fun {s t} hs hts => ⟨hLfin.mem_of_subset hs.1 hts, ?_⟩,
      hLfin.bounded.imp fun _ hU t ht => hU t ht.1⟩
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact Or.inl rfl
    refine Or.inr (hBd (hs.1.resolve_left (ht.mono hts).ne_empty) ?_ hts ht)
    exact hs.2.resolve_left (ht.mono hts).ne_empty
  -- the capped complex
  obtain ⟨o, ho⟩ := exists_notMem (univ.image φ)
  have hoφ : ∀ i, φ i ≠ o := fun i h => ho (h ▸ mem_image_of_mem φ (mem_univ i))
  let L' : AbstractSimplicialComplex (Option α) :=
    { faces := {s | s.Nonempty ∧ eraseNone s ∈ baseFaces L ∧ (none ∈ s → eraseNone s ∈ B)}
      isRelLowerSet_faces := fun {s} hs => ⟨hs.1, fun t hts ht =>
        have hsub : eraseNone t ⊆ eraseNone s := fun x hx =>
          mem_eraseNone.2 (hts (mem_eraseNone.1 hx))
        ⟨ht, hLfin.mem_of_subset hs.2.1 hsub,
          fun h => hBfin.mem_of_subset (hs.2.2 (hts h)) hsub⟩⟩
      singleton_mem := fun x => ⟨singleton_nonempty x, by
        cases x with
        | none =>
          rw [show eraseNone {(none : Option α)} = ∅ by ext; simp]
          exact ⟨hLfin.empty_mem, fun _ => hBfin.empty_mem⟩
        | some i =>
          rw [show eraseNone {some i} = ({i} : Finset α) by ext; simp]
          exact ⟨Or.inr (L.singleton_mem i), fun h => absurd h (by simp)⟩⟩ }
  have hL'mem : ∀ s : Finset (Option α),
      s ∈ baseFaces L' ↔ eraseNone s ∈ baseFaces L ∧ (none ∈ s → eraseNone s ∈ B) := by
    intro s
    refine ⟨?_, fun h => s.eq_empty_or_nonempty.imp id fun hs => ⟨hs, h⟩⟩
    rintro (rfl | hs)
    · rw [eraseNone_empty]
      exact ⟨hLfin.empty_mem, fun h => absurd h (notMem_empty none)⟩
    · exact hs.2
  let φ' : Option α ↪ V := ⟨fun x => x.elim o φ, by
    rintro (_ | i) (_ | j) h
    exacts [rfl, absurd h.symm (hoφ j), absurd h (hoφ i), congrArg some (φ.injective h)]⟩
  have herase : ∀ s : Finset (Option α), (s.image φ').erase o = (eraseNone s).image φ := by
    intro s
    ext x
    simp only [mem_erase, mem_image, mem_eraseNone]
    constructor
    · rintro ⟨hne, (_ | i), hi, rfl⟩
      exacts [absurd rfl hne, ⟨i, hi, rfl⟩]
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hoφ i, some i, hi, rfl⟩
  have hnone : ∀ s : Finset (Option α), o ∈ s.image φ' ↔ none ∈ s := fun s => by
    refine ⟨fun h => ?_, fun h => mem_image_of_mem φ' h⟩
    obtain ⟨(_ | i), hi, e⟩ := mem_image.1 h
    exacts [hi, absurd e (hoφ i)]
  have hoK : ∀ t ∈ rename φ (baseFaces L), o ∉ t := by
    rintro _ ⟨u, -, rfl⟩ h
    obtain ⟨i, -, e⟩ := mem_image.1 h
    exact hoφ i e
  have hX : rename φ (baseFaces L) ∪ coneOn o (rename φ B) = rename φ' (baseFaces L') := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, hut, hB⟩ : ∃ u ∈ baseFaces L, u.image φ = t.erase o ∧ (o ∈ t → u ∈ B) := by
        rcases ht with ht | ⟨u, hu, e⟩
        · have := hoK t ht
          obtain ⟨u, hu, rfl⟩ := ht
          exact ⟨u, hu, (erase_eq_of_notMem this).symm, fun h => absurd h this⟩
        · exact ⟨u, hu.1, e, fun _ => hu⟩
      let s₀ : Finset (Option α) := u.map Function.Embedding.some
      refine ⟨if o ∈ t then insert none s₀ else s₀, (hL'mem _).2 ?_, ?_⟩
      · have e : eraseNone (if o ∈ t then insert none s₀ else s₀) = u := by
          ext i
          split_ifs <;> simp [s₀, mem_eraseNone]
        rw [e]
        refine ⟨hu, fun h => hB ?_⟩
        by_contra hot
        simp [hot, s₀] at h
      · show Finset.image φ' _ = t
        have e₀ : s₀.image φ' = t.erase o := by
          rw [← hut]
          simp only [s₀, map_eq_image, image_image]
          rfl
        split_ifs with hot
        · rw [image_insert, e₀]
          exact insert_erase hot
        · rw [e₀, erase_eq_of_notMem hot]
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨hs, hsB⟩ := (hL'mem s).1 hs
      by_cases hn : none ∈ s
      · exact Or.inr ⟨_, hsB hn, (herase s).symm⟩
      · refine Or.inl ⟨_, hs, ?_⟩
        show Finset.image φ (eraseNone s) = Finset.image φ' s
        rw [← herase, erase_eq_of_notMem fun h => hn ((hnone s).1 h)]
  -- the cone over the link in the capped complex
  have hcone : ∀ v (z : Option α → ℝ), z ∈ linkCone L' (some v) ↔
      (fun i => z (some i)) ∈ linkCone L v ∧ 0 ≤ z none ∧
        (z none ≠ 0 → insert v (univ.filter fun i => z (some i) ≠ 0) ∈ Bd) := by
    intro v z
    constructor
    · rintro ⟨h0, s, hs, hvs, hz⟩
      have hv : v ∈ eraseNone s := mem_eraseNone.2 hvs
      have hu : eraseNone s ∈ L.faces := hs.2.1.resolve_left (ne_empty_of_mem hv)
      refine ⟨⟨fun i => h0 _, _, hu, hv, fun i hi => hz _ fun h => hi ?_⟩, h0 none, fun hn => ?_⟩
      · exact mem_erase.2 ⟨fun e => ne_of_mem_erase h (congrArg some e),
          mem_eraseNone.2 (mem_of_mem_erase h)⟩
      · have hns : none ∈ s := mem_of_mem_erase (by_contra fun h => hn (hz none h))
        refine hBd hu ((hs.2.2 hns).2.resolve_left (ne_empty_of_mem hv)) ?_ (insert_nonempty _ _)
        exact insert_subset hv fun i hi => mem_eraseNone.2
          (mem_of_mem_erase (by_contra fun h => (mem_filter.1 hi).2 (hz _ h)))
    · rintro ⟨⟨h0, t, ht, hvt, hz⟩, hn0, hn⟩
      refine ⟨fun x => by cases x with | none => exact hn0 | some i => exact h0 i, ?_⟩
      set u := insert v (univ.filter fun i => z (some i) ≠ 0)
      have hu : u ∈ L.faces := (L.isRelLowerSet_faces ht).2 (insert_subset hvt fun i hi =>
        mem_of_mem_erase (by_contra fun h => (mem_filter.1 hi).2 (hz i h))) (insert_nonempty _ _)
      let s₀ : Finset (Option α) := u.map Function.Embedding.some
      refine ⟨if z none = 0 then s₀ else insert none s₀, ?_, ?_, fun x hx => ?_⟩
      · have e : eraseNone (if z none = 0 then s₀ else insert none s₀) = u := by
          ext i
          split_ifs <;> simp [s₀, mem_eraseNone]
        refine ⟨⟨some v, by split_ifs <;> simp [s₀, u]⟩, ?_⟩
        rw [e]
        refine ⟨Or.inr hu, fun h => ⟨Or.inr hu, Or.inr (hn fun hz' => ?_)⟩⟩
        simp [hz', s₀] at h
      · split_ifs <;> simp [s₀, u]
      · cases x with
        | none =>
          by_contra h
          simp [h] at hx
        | some i =>
          by_contra h
          have hiv : i ≠ v := fun e => h (e ▸ hz v (notMem_erase v t))
          refine hx (mem_erase.2 ⟨fun e => hiv (Option.some.inj e), ?_⟩)
          split_ifs <;> simp [s₀, u, h]
  refine IsFilling.of_sphereLinks (o := o) (hLfin.rename φ) (hBfin.rename φ)
    (fun t ⟨u, hu, e⟩ => ⟨u, hu.1, e⟩) hoK ?_ ?_
  · intro x hxo hx
    obtain ⟨v, rfl⟩ : ∃ v, φ v = x := by
      rw [hX] at hx
      obtain ⟨s, -, hs⟩ := hx
      have hxs : x ∈ s.image φ' := (show s.image φ' = {x} from hs).symm ▸ mem_singleton_self x
      obtain ⟨(_ | i), -, rfl⟩ := mem_image.1 hxs
      exacts [absurd rfl hxo, ⟨i, rfl⟩]
    suffices hb : ∃ b : Option α → E,
        Set.BijOn (fun z : Option α → ℝ => ∑ i, z i • b i) (linkCone L' (some v)) Set.univ by
      obtain ⟨b, hb⟩ := hb
      obtain ⟨p, _, Lk, hlink, hbij, -⟩ := exists_link_fan φ' (some v) b hb
      show IsSphere (Module.finrank ℝ E + 1 - 1) (Pachner.link _ {φ' (some v)})
      rw [hX, ← hlink, Nat.add_sub_cancel]
      exact isSphere_of_fan _ _ hbij
    by_cases hv : {v} ∈ Bd
    · obtain ⟨a, ⟨hmaps, hinj, hsurj⟩, hzero⟩ := hbd v hv
      obtain ⟨e, he⟩ := LinearMap.surjective hl 1
      refine ⟨fun x => x.elim (-e) a, fun _ _ => Set.mem_univ _, fun y hy y' hy' h => ?_,
        fun w _ => ?_⟩
      · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some] at h
        obtain ⟨hy, hy0, hyn⟩ := (hcone v y).1 hy
        obtain ⟨hy', hy0', hyn'⟩ := (hcone v y').1 hy'
        have hl' := congrArg l h
        simp only [map_add, map_smul, map_neg, he, smul_eq_mul, mul_neg, mul_one] at hl'
        have h1 : 0 ≤ l (∑ i, y (some i) • a i) := hmaps hy
        have h2 : 0 ≤ l (∑ i, y' (some i) • a i) := hmaps hy'
        have hn : y none = y' none := by
          by_cases hz : y none = 0 <;> by_cases hz' : y' none = 0
          · rw [hz, hz']
          · have := (hzero _ hy').2 (hyn' hz')
            linarith
          · have := (hzero _ hy).2 (hyn hz)
            linarith
          · have := (hzero _ hy).2 (hyn hz)
            have := (hzero _ hy').2 (hyn' hz')
            linarith
        funext x
        cases x with
        | none => exact hn
        | some i =>
          rw [hn, add_left_cancel_iff] at h
          exact congrFun (hinj hy hy' h) i
      · rcases le_or_gt 0 (l w) with hw | hw
        · obtain ⟨z, hz, hzw⟩ := hsurj hw
          exact ⟨fun x => x.elim 0 z, (hcone v _).2 ⟨hz, le_rfl, fun h => absurd rfl h⟩,
            by simpa [Fintype.sum_option] using hzw⟩
        · have hw' : (w - l w • e) ∈ {w | 0 ≤ l w} := by simp [map_sub, map_smul, he]
          obtain ⟨z, hz, hzw⟩ := hsurj hw'
          refine ⟨fun x => x.elim (-l w) z, (hcone v _).2 ⟨hz, neg_nonneg.2 hw.le,
            fun _ => (hzero z hz).1 ?_⟩, ?_⟩
          · simp only at hzw
            rw [hzw]
            simp [map_sub, map_smul, he]
          · simp only at hzw
            simp [Fintype.sum_option, hzw]
    · obtain ⟨a, -, hinj, hsurj⟩ := hin v hv
      have hflat : ∀ y ∈ linkCone L' (some v), y none = 0 := fun y hy => by
        obtain ⟨⟨-, t, ht, hvt, hz⟩, -, hn⟩ := (hcone v y).1 hy
        refine by_contra fun h => hv (hBd ?_ (hn h) (singleton_subset_iff.2 (mem_insert_self v _))
          (singleton_nonempty v))
        exact (L.isRelLowerSet_faces ht).2 (insert_subset hvt fun i hi => mem_of_mem_erase
          (by_contra fun h => (mem_filter.1 hi).2 (hz i h))) (insert_nonempty _ _)
      refine ⟨fun x => x.elim 0 a, fun _ _ => Set.mem_univ _, fun y hy y' hy' h => ?_,
        fun w _ => ?_⟩
      · simp only [Fintype.sum_option, Option.elim_none, Option.elim_some, smul_zero, zero_add] at h
        funext x
        cases x with
        | none => rw [hflat y hy, hflat y' hy']
        | some i => exact congrFun (hinj ((hcone v y).1 hy).1 ((hcone v y').1 hy').1 h) i
      · obtain ⟨z, hz, hzw⟩ := hsurj (Set.mem_univ w)
        exact ⟨fun x => x.elim 0 z, (hcone v _).2 ⟨hz, le_rfl, fun h => absurd rfl h⟩,
          by simpa [Fintype.sum_option] using hzw⟩
  · rintro x ⟨u, hu, hux⟩
    have hxu : x ∈ u.image φ := (show u.image φ = {x} from hux).symm ▸ mem_singleton_self x
    obtain ⟨v, hvu, rfl⟩ := mem_image.1 hxu
    have hv : {v} ∈ Bd := hBd (hu.1.resolve_left (ne_empty_of_mem hvu))
      (hu.2.resolve_left (ne_empty_of_mem hvu)) (singleton_subset_iff.2 hvu) (singleton_nonempty v)
    obtain ⟨a, hfan, hzero⟩ := hbd v hv
    let S : Finset α := univ.filter fun i => i ≠ v ∧ {v, i} ∈ Bd ∧ {v, i} ∈ L.faces
    have hS : ∀ {t : Finset α} (i), t ∈ L.faces → v ∈ t → i ∈ t.erase v → (i ∈ S ↔ {v, i} ∈ Bd) :=
      fun {t} i ht hvt hi => by
        simp only [S, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2.1, fun h => ⟨ne_of_mem_erase hi, h, (L.isRelLowerSet_faces ht).2
          (insert_subset hvt (singleton_subset_iff.2 (mem_of_mem_erase hi)))
          (insert_nonempty _ _)⟩⟩
    have hflat : ∀ z ∈ linkCone L v,
        l (∑ i, z i • a i) = 0 ↔ ∀ i, z i ≠ 0 → φ i ∈ S.image φ := by
      rintro z ⟨hz0, t, ht, hvt, hzt⟩
      have hsupp : univ.filter (z · ≠ 0) ⊆ t.erase v := fun i hi =>
        by_contra fun h => (mem_filter.1 hi).2 (hzt i h)
      rw [hzero z ⟨hz0, t, ht, hvt, hzt⟩]
      constructor
      · intro h i hi
        have hi' : i ∈ univ.filter (z · ≠ 0) := mem_filter.2 ⟨mem_univ i, hi⟩
        exact mem_image_of_mem φ ((hS i ht hvt (hsupp hi')).2 (hBd ((L.isRelLowerSet_faces ht).2
          (insert_subset hvt (hsupp.trans (erase_subset v t))) (insert_nonempty _ _)) h
          (insert_subset_insert v (singleton_subset_iff.2 hi')) (insert_nonempty _ _)))
      · intro h
        rw [← hzero z ⟨hz0, t, ht, hvt, hzt⟩, map_sum]
        refine sum_eq_zero fun i _ => ?_
        by_cases hi : z i = 0
        · rw [hi, zero_smul, map_zero]
        have hit : i ∈ t.erase v := hsupp (mem_filter.2 ⟨mem_univ i, hi⟩)
        obtain ⟨j, hj, e⟩ := mem_image.1 (h i hi)
        obtain rfl := φ.injective e
        have hsingle : (Pi.single j 1 : α → ℝ) ∈ linkCone L v :=
          ⟨fun k => by simp only [Pi.single_apply]; split_ifs <;> norm_num, t, ht, hvt,
            fun k hk => Pi.single_eq_of_ne (fun e' : k = j => hk (e' ▸ hit)) _⟩
        have hj0 := (hzero _ hsingle).2 <| by
          convert ((hS j ht hvt hit).1 hj) using 2
          ext k
          simp [Pi.single_apply]
        simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', mem_univ,
          if_true] at hj0
        rw [map_smul, hj0, smul_zero]
    obtain ⟨d, hd, hc⟩ := exists_haveCommonSubdivision_link φ v a hl hfan hflat
    have hvK : {φ v} ∈ rename φ (baseFaces L) :=
      ⟨{v}, Or.inr (L.singleton_mem v), image_singleton φ v⟩
    refine ⟨S.image φ, hc.isConeable hd ((hLfin.rename φ).link hvK), ?_⟩
    ext t
    rw [mem_boundaryPart]
    constructor
    · rintro ⟨⟨hvt, w, hw, hwt⟩, htS⟩
      have hwt' : w.image φ = {φ v} ∪ t := hwt
      have hvw : v ∈ w := by
        obtain ⟨i, hi, e⟩ :=
          mem_image.1 (hwt'.symm ▸ mem_union_left t (mem_singleton_self (φ v)))
        exact φ.injective e ▸ hi
      have hwf : w ∈ L.faces := hw.resolve_left (ne_empty_of_mem hvw)
      let z : α → ℝ := fun i => if i ∈ w.erase v then 1 else 0
      have hz : z ∈ linkCone L v :=
        ⟨fun i => by simp only [z]; split_ifs <;> norm_num, w, hwf, hvw, fun i hi => if_neg hi⟩
      have hwB : w ∈ Bd := by
        have h := (hzero z hz).1 ((hflat z hz).2 fun i hi => htS ?_)
        · convert h using 1
          rw [show univ.filter (z · ≠ 0) = w.erase v by ext; simp [z], insert_erase hvw]
        · have hiw : i ∈ w.erase v := by_contra fun h => hi (if_neg h)
          have := hwt' ▸ mem_image_of_mem φ (mem_of_mem_erase hiw)
          exact (mem_union.1 this).resolve_left fun h =>
            ne_of_mem_erase hiw (φ.injective (mem_singleton.1 h))
      exact ⟨hvt, w, ⟨hw, Or.inr hwB⟩, hwt⟩
    · rintro ⟨hvt, w, hw, hwt⟩
      have hwt' : w.image φ = {φ v} ∪ t := hwt
      refine ⟨⟨hvt, w, hw.1, hwt⟩, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := mem_image.1 (hwt'.symm ▸ mem_union_right _ hx : x ∈ w.image φ)
      have hvw : v ∈ w := by
        obtain ⟨j, hj, e⟩ :=
          mem_image.1 (hwt'.symm ▸ mem_union_left t (mem_singleton_self (φ v)))
        exact φ.injective e ▸ hj
      have hne := ne_empty_of_mem hvw
      have hiv : i ∈ w.erase v :=
        mem_erase.2 ⟨fun e => disjoint_singleton_left.1 hvt (e ▸ hx), hi⟩
      exact mem_image_of_mem φ ((hS i (hw.1.resolve_left hne) hvw hiv).2 (hBd
        (hw.1.resolve_left hne) (hw.2.resolve_left hne)
        (insert_subset hvw (singleton_subset_iff.2 hi)) (insert_nonempty _ _)))

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (m + 1)) M]
  [IsManifold (𝓡∂ (m + 1)) 1 M] {T : TriangulationB M}

/-- A triangulation of class `C¹` of a manifold with boundary, placed on a type of vertices, is a
filling of its boundary complex. -/
theorem IsBoundarySet.isFilling {Bd : Set (Finset (Fin T.numVertices))}
    (hT : T.IsOfClass (𝓡∂ (m + 1)) 1) (hBd : IsBoundarySet (m := m) T Bd)
    (φ : Fin T.numVertices ↪ V) :
    IsFilling (m + 1) (rename φ {s | s ∈ baseFaces T.complex ∧ (s = ∅ ∨ s ∈ Bd)})
      (rename φ (baseFaces T.complex)) := by
  let l : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin (m + 1)) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).toLinearMap
  have hl : l ≠ 0 := fun h => by
    simpa [l] using LinearMap.congr_fun h (EuclideanSpace.single 0 1)
  have := isFilling_of_fans (L := T.complex) (Bd := Bd) φ
    (fun t s ht htB hst hs => hBd.mem_of_subset ht htB hst hs) hl
    (fun v hv => ?_) fun v hv => ?_
  · rwa [finrank_euclideanSpace_fin] at this
  · obtain ⟨a, hinj, hsurj⟩ := exists_innerFan hT hBd hv
    exact ⟨a, Set.mapsTo_univ _ _, hinj, hsurj⟩
  · obtain ⟨a, hinj, hsurj, hsign⟩ := exists_boundarySetFan hT hBd hv
    exact ⟨a, ⟨fun z hz => (hsign z hz).1, hinj, hsurj⟩, fun z hz => (hsign z hz).2⟩

end DefectTQFT
