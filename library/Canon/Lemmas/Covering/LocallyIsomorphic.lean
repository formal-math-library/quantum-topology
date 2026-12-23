/-
Coverings with two sheets of a part of a simply connected space that are locally isomorphic.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Lemmas.Covering.DoubleCover
import Mathlib.Algebra.Group.Action.Option

/-!
# Coverings with two sheets that are locally isomorphic

Let `D` be an open subset of a simply connected space `X` that is dense and connected near every
point of `X`, such as the complement of a submanifold of codimension two.  Two coverings of `D` with
two sheets that are isomorphic near every point of `X` are isomorphic: the local isomorphisms are
the sections of a covering of `X` with two sheets.

## Main result

* `IsCoveringMap.exists_homeomorph_of_locally`
-/

open Set Topology Filter

namespace IsCoveringMap

variable {X N N' : Type*} [TopologicalSpace X] [TopologicalSpace N] [TopologicalSpace N']
  {D : Set X} {q : N → D} {q' : N' → D}

/-- Two lifts that agree at a point agree near it. -/
theorem eventually_eq_of_eq {E A B : Type*} [TopologicalSpace E] [TopologicalSpace A]
    [TopologicalSpace B] {p : E → B} (hp : IsCoveringMap p) {f g : A → E} {a : A}
    (hf : ContinuousAt f a) (hg : ContinuousAt g a) (h : f a = g a)
    (hfg : ∀ᶠ b in 𝓝 a, p (f b) = p (g b)) : ∀ᶠ b in 𝓝 a, f b = g b := by
  obtain ⟨e, he, rfl⟩ := hp.isLocalHomeomorph (f a)
  filter_upwards [hfg, hf.eventually (e.open_source.mem_nhds he),
    hg.eventually (e.open_source.mem_nhds (h ▸ he))] with b hb h1 h2 using e.injOn h1 h2 hb

/-- **Coverings with two sheets that are locally isomorphic** on a part of a simply connected space
are isomorphic. -/
theorem exists_homeomorph_of_locally [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hD : IsOpen D) (hq : IsCoveringMap q) (hq' : IsCoveringMap q')
    (h2 : ∀ x, (q ⁻¹' {x}).ncard = 2) (h2' : ∀ x, (q' ⁻¹' {x}).ncard = 2)
    (hconn : ∀ x : X, ∀ V ∈ 𝓝 x, ∃ W ∈ 𝓝 x, W ⊆ V ∧ (W ∩ D).Nonempty ∧ IsPreconnected (W ∩ D))
    (hloc : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ φ : N → N', ∀ n, (q n : X) ∈ V →
      ContinuousAt φ n ∧ q' (φ n) = q n ∧ ∀ m, q m = q n → φ m = φ n → m = n) :
    ∃ ψ : N ≃ₜ N', ∀ n, q' (ψ n) = q n := by
  classical
  obtain ⟨τ, hτ, hτn, hττ⟩ := hq.exists_homeomorph_of_ncard_preimage_eq_two h2
  obtain ⟨τ', hτ', hτn', hττ'⟩ := hq'.exists_homeomorph_of_ncard_preimage_eq_two h2'
  have hfib : ∀ {m n}, q m = q n → m = n ∨ m = τ n := fun {m n} h => by
    by_contra! hc
    exact hc.2 (eq_of_ne_of_ncard_preimage_eq_two h2 hc.1 h (hτn n) (hτ n))
  have hfib' : ∀ {m n}, q' m = q' n → m = n ∨ m = τ' n := fun {m n} h => by
    by_contra! hc
    exact hc.2 (eq_of_ne_of_ncard_preimage_eq_two h2' hc.1 h (hτn' n) (hτ' n))
  choose V hV hxV φ hφ using hloc
  have hφτ : ∀ {x n}, (q n : X) ∈ V x → φ x (τ n) = τ' (φ x n) := fun {x n} h =>
    (hfib' ((hφ x (τ n) (by rwa [hτ])).2.1.trans
      ((hτ n).trans (hφ x n h).2.1.symm))).resolve_left fun h0 =>
        hτn n ((hφ x n h).2.2 _ (hτ n) h0)
  -- the group of the identity and the exchange of the sheets
  let G : Subgroup (Equiv.Perm N') := Subgroup.zpowers τ'.toEquiv
  have hG : ∀ g : G, g = 1 ∨ ∀ n : N', g • n = τ' n := by
    have h1 : (τ'.toEquiv : Equiv.Perm N') ^ (2 : ℤ) = 1 := Equiv.ext fun n => hττ' n
    rintro ⟨_, k, rfl⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · exact Or.inl (Subtype.ext (by simp [zpow_mul, h1]))
    · refine Or.inr fun n => ?_
      show ((τ'.toEquiv : Equiv.Perm N') ^ (2 * m + 1)) n = τ' n
      rw [zpow_add, zpow_mul, h1, one_zpow, one_mul, zpow_one]
      rfl
  have hcomm : ∀ (g : G) n, g • τ' n = τ' (g • n) := fun g n => by
    rcases hG g with rfl | h
    · simp
    · rw [h, h]
  -- the values of the local isomorphisms at a point of each fibre
  choose μ hμ using fun x : D => nonempty_of_ncard_ne_zero (s := q ⁻¹' {x}) (by simp [h2])
  let f : X → X → Option N' := fun x y => if h : y ∈ D then some (φ x (μ ⟨y, h⟩)) else none
  have hf : ∀ x (y : D), f x y = some (φ x (μ y)) := fun x y => dif_pos y.2
  have key₀ : ∀ {i j m n} {g g' : G}, q m = q n → (q n : X) ∈ V i → (q n : X) ∈ V j →
      g • φ i m = g' • φ j m → g • φ i n = g' • φ j n := fun {i j m n g g'} hmn hi hj h => by
    rcases hfib hmn with rfl | rfl
    · exact h
    · rw [hφτ hi, hφτ hj, hcomm, hcomm] at h
      exact τ'.injective h
  have key : ∀ {i j n} {g g' : G}, (q n : X) ∈ V i → (q n : X) ∈ V j →
      g • f i (q n) = g' • f j (q n) → g • φ i n = g' • φ j n := fun {i j n g g'} hi hj h => by
    rw [hf, hf, Option.smul_some, Option.smul_some, Option.some_inj] at h
    exact key₀ (hμ (q n)) hi hj h
  have hcompat : ∀ i j, ∀ x ∈ V i ∩ V j, ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y := by
    intro i j x hx
    obtain ⟨W, hW, hWV, -, hWc⟩ := hconn x _ (((hV i).inter (hV j)).mem_nhds hx)
    let t : G := ⟨τ'.toEquiv, Subgroup.mem_zpowers _⟩
    let A : G → Set N := fun g => interior {n | φ j n = g • φ i n}
    have hA : ∀ g, IsOpen (Subtype.val '' (q '' A g)) := fun g =>
      hD.isOpenMap_subtype_val _ (hq.isLocalHomeomorph.isOpenMap _ isOpen_interior)
    -- near a point the two isomorphisms agree or differ by the exchange of the sheets
    have hor : ∀ {n}, (q n : X) ∈ V i ∩ V j → n ∈ A 1 ∨ n ∈ A t := fun {n} h => by
      have hi := hφ i n h.1
      have hj := hφ j n h.2
      have hE : ∀ᶠ m in 𝓝 n, q' (φ j m) = q' (φ i m) :=
        ((continuous_subtype_val.comp hq.continuous).continuousAt.eventually
          (((hV i).inter (hV j)).mem_nhds h)).mono fun m hm =>
            (hφ j m hm.2).2.1.trans (hφ i m hm.1).2.1.symm
      rcases hfib' (hj.2.1.trans hi.2.1.symm) with h1 | h1
      · refine Or.inl (mem_interior_iff_mem_nhds.2 ?_)
        filter_upwards [hq'.eventually_eq_of_eq hj.1 hi.1 h1 hE] with m hm
        simpa using hm
      · exact Or.inr (mem_interior_iff_mem_nhds.2 (hq'.eventually_eq_of_eq hj.1
          (τ'.continuous.continuousAt.comp hi.1) h1 (hE.mono fun m hm => hm.trans (hτ' _).symm)))
    have hend : ∀ g, W ∩ D ⊆ Subtype.val '' (q '' A g) → ∃ g : G, ∀ᶠ y in 𝓝 x, f j y = g • f i y :=
      fun g h => ⟨g, by
        filter_upwards [hW] with y hy
        by_cases hyD : y ∈ D
        · obtain ⟨_, ⟨m, hm, rfl⟩, rfl⟩ := h ⟨hy, hyD⟩
          have h1 : m ∈ {n | φ j n = g • φ i n} := interior_subset hm
          have h2 := key₀ (n := μ (q m)) (g := g) (g' := 1) (hμ (q m)).symm
            (by rw [hμ]; exact (hWV hy).1) (by rw [hμ]; exact (hWV hy).2)
            (h1.symm.trans (one_smul _ _).symm)
          rw [hf, hf, Option.smul_some, h2, one_smul]
        · simp only [f, dif_neg hyD, Option.smul_none]⟩
    refine (isPreconnected_iff_subset_of_disjoint.1 hWc _ _ (hA 1) (hA t) (fun y hy => ?_) ?_).elim
      (hend _) (hend _)
    · have h1 : (q (μ ⟨y, hy.2⟩) : X) = y := congrArg Subtype.val (hμ ⟨y, hy.2⟩)
      exact (hor (by rw [h1]; exact hWV hy.1)).imp (fun h => ⟨_, ⟨_, h, rfl⟩, h1⟩)
        fun h => ⟨_, ⟨_, h, rfl⟩, h1⟩
    · rw [← not_nonempty_iff_eq_empty]
      rintro ⟨_, ⟨hy, -⟩, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, _, ⟨n, hn, rfl⟩, h⟩
      have hm' : m ∈ {n | φ j n = (1 : G) • φ i n} := interior_subset hm
      have hn' : n ∈ {n | φ j n = t • φ i n} := interior_subset hn
      have h1 := key₀ (g := 1) (g' := 1) (Subtype.ext h).symm (h.symm ▸ (hWV hy).1)
        (h.symm ▸ (hWV hy).2) (hm'.symm.trans (one_smul _ _).symm)
      rw [one_smul, one_smul] at h1
      exact hτn' _ (hn'.symm.trans h1.symm)
  have hrigid : ∀ i, ∀ x ∈ V i, ∀ g : G, (∀ᶠ y in 𝓝 x, g • f i y = f i y) → g = 1 := by
    intro i x hx g hg
    obtain ⟨W, -, hWV, ⟨y, hyW, hyD⟩, -⟩ := hconn x _ hg
    have h : g • f i y = f i y := hWV hyW
    rw [hf i ⟨y, hyD⟩, Option.smul_some, Option.some_inj] at h
    exact (hG g).resolve_right fun h1 => hτn' _ ((h1 _).symm.trans h)
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul hV (fun x => ⟨x, hxV x⟩) hcompat hrigid
  choose g hg using fun x : X => hdev x x (hxV x)
  let ψ : N → N' := fun n => g (q n) • φ (q n) n
  have hψ : ∀ n, ∀ᶠ m in 𝓝 n, ψ m = g (q n) • φ (q n) m := fun n => by
    have h1 := (continuous_subtype_val.comp hq.continuous).continuousAt.eventually
      (eventually_eventually_nhds.2 (hg (q n)))
    have h2 := (continuous_subtype_val.comp hq.continuous).continuousAt.eventually
      ((hV (q n)).mem_nhds (hxV (q n)))
    filter_upwards [h1, h2] with m hm hmV
    exact key (hxV _) hmV ((hg (q m)).self_of_nhds.symm.trans hm.self_of_nhds)
  have hψq : ∀ n, q' (ψ n) = q n := fun n => by
    rcases hG (g (q n)) with h | h
    · simpa only [ψ, h, one_smul] using (hφ _ n (hxV _)).2.1
    · simpa only [ψ, h, hτ'] using (hφ _ n (hxV _)).2.1
  have hψτ : ∀ n, ψ (τ n) = τ' (ψ n) := fun n => by
    simp only [ψ, hτ, hφτ (hxV _), hcomm]
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun n => by
    have hc := (hφ _ n (hxV _)).1
    refine ContinuousAt.congr ?_ ((hψ n).mono fun m hm => hm.symm)
    rcases hG (g (q n)) with h | h
    · simpa only [h, one_smul] using hc
    · simp only [h]
      exact τ'.continuous.continuousAt.comp hc
  have hl : IsLocalHomeomorph ψ := .of_comp (g := q')
    ((funext hψq : q' ∘ ψ = q) ▸ hq.isLocalHomeomorph) hq'.isLocalHomeomorph hψc
  refine ⟨hl.toHomeomorphOfBijective ⟨fun m n h => ?_, fun n => ?_⟩, hψq⟩
  · refine (hfib ((hψq m).symm.trans ((congrArg q' h).trans (hψq n)))).resolve_right fun h1 => ?_
    rw [h1, hψτ] at h
    exact hτn' _ h
  · rcases hfib' ((hψq (μ (q' n))).trans (hμ _)) with h | h
    · exact ⟨_, h⟩
    · exact ⟨τ (μ (q' n)), by rw [hψτ, h, hττ']⟩

end IsCoveringMap
