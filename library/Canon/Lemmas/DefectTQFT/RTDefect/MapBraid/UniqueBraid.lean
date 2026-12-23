/-
The ribbon braids of one map of a decorated sphere.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.ChartChange
import Canon.Lemmas.DefectTQFT.RTDefect.MapBraid.FirstWall
import Canon.Lemmas.DefectTQFT.RTDefect.SphereKernel

/-!
# The ribbon braids of one map

A map of a drawn sphere has more than one ribbon braid, since a braid is seen from a point behind
the equator.  Two of them differ by a braid that moves nothing on the sphere.

## Main results

* `DefectTQFT.RTDefect.HasRibbonBraid.exists_isPush`: **two ribbon braids of one map**.
-/

open CategoryTheory DefectTQFT.StratifiedComplex ComplementaryLemmas.RTDefect FurtherNotions.RTDefect
open FurtherTheory FurtherTheory.RTDefect
open Braid (BraidGroup artinRepresentation)
open Published3 (closedBraidLongitude.strand)

noncomputable section

universe v

namespace DefectTQFT.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {d : SphereDrawing P E}
  {left right : ℕ} {back : ∀ b, Fin (d.marks b).length → ℕ} {h : IsEquator d left right back}
  {f : d.sphere.Space ≃ₜ d.sphere.Space} {β β' : BraidGroup (size d.marks)}
  {π π' : Equiv.Perm (Puncture d.marks)} {r r' : Puncture d.marks → ℤ}

/-- Two ribbon braids of one map move the punctures alike, and they turn them alike up to full
turns. -/
theorem HasRibbonBraid.exists_eq_add (H : HasRibbonBraid h f β π r)
    (H' : HasRibbonBraid h f β' π' r') : π = π' ∧ ∀ q, d.around q.1 q.2 ≠ [] →
      ∃ n : ℤ, r q = r' q + n * (d.around q.1 q.2).length := by
  obtain rfl : π = π' := by
    ext1 q
    obtain ⟨x, hx⟩ := exists_support_eq_mark d q
    exact Supplements.injective_getElem d.nodup_marks
      (Finset.singleton_injective ((H.2.1 q x hx).symm.trans (H'.2.1 q x hx)))
  refine ⟨rfl, fun q hq => ?_⟩
  obtain ⟨-, -, c, g, ε, -, -, -, hH⟩ := H
  obtain ⟨-, -, c', g', ε', -, -, -, hH'⟩ := H'
  have hT : 0 < (d.around q.1 q.2).length := List.length_pos_iff.2 hq
  obtain ⟨u, hu⟩ : ∃ u, (d.around q.1 q.2)[((0 : ℤ) % (d.around q.1 q.2).length).toNat]? = some u :=
    ⟨_, List.getElem?_eq_getElem (by simpa using hT)⟩
  obtain ⟨x, hx, h₁, h₂⟩ := exists_near (isInward_of_getElem? q hu).1
    fun x₀ hx₀ => (hH q x₀ hx₀).and (hH' q x₀ hx₀)
  obtain ⟨y, hy, hfx⟩ := (h₁ 0 u hu hx).1
  obtain ⟨y', hy', hfx'⟩ := (h₂ 0 u hu hx).1
  obtain rfl : y = y' := by
    have h : y ∈ d.sphere.support (f x).1 := by simp [hfx]
    rw [hfx', Finset.mem_insert, Finset.mem_singleton] at h
    exact h.resolve_left (isInward_of_getElem? _ hy).1.1.symm
  have hnd : (d.around (π q).1 (π q).2).Nodup := by
    obtain ⟨-, star, hs, hn, -⟩ := (d.isPuncture (π q).1 (π q).2).isAround
    exact (List.nodup_cons.1 (hn.sublist hs)).2
  have e := (List.getElem?_inj (List.getElem?_eq_some_iff.1 hy).1 hnd).1 (hy.trans hy'.symm)
  have e' : (0 + r' q) % (d.around q.1 q.2).length = (0 + r q) % (d.around q.1 q.2).length := by
    have h₁ := Int.emod_nonneg (0 + r q) (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
    have h₂ := Int.emod_nonneg (0 + r' q) (by omega : ((d.around q.1 q.2).length : ℤ) ≠ 0)
    omega
  obtain ⟨n, hn⟩ := Int.ModEq.dvd e'
  exact ⟨n, by linarith⟩

/-- **Two ribbon braids of one map** differ on loops by a conjugation, and the ways of a strand by
this conjugation and full turns. -/
theorem HasRibbonBraid.exists_conj (H : HasRibbonBraid h f β π r) (H' : HasRibbonBraid h f β' π r')
    (hN : 2 ≤ size d.marks) : ∃ v : FreeGroup (Fin (size d.marks)),
      (∀ w, (v * artinRepresentation _ β' w * v⁻¹)⁻¹ * artinRepresentation _ β w ∈
        Subgroup.normalClosure {((List.finRange (size d.marks)).map FreeGroup.of).prod}) ∧
      ∀ q, d.around q.1 q.2 ≠ [] → ∀ n : ℤ, r q = r' q + n * (d.around q.1 q.2).length →
        (v * closedBraidLongitude.strand β' (place q) *
          FreeGroup.of (place (π q)) ^ (if q.1 then -n else n))⁻¹ *
            closedBraidLongitude.strand β (place q) ∈
          Subgroup.normalClosure {((List.finRange (size d.marks)).map FreeGroup.of).prod} := by
  have hlen (q) : (d.around (π q).1 (π q).2).length = (d.around q.1 q.2).length := by
    rw [(d.isPuncture (π q).1 (π q).2).label_ends.length_eq, (H.1 q).2.1,
      (d.isPuncture q.1 q.2).label_ends.length_eq]
  obtain ⟨hπ, -, c, g, ε, hc, hg, hε, hH⟩ := H
  obtain ⟨-, -, c', g', ε', hc', hg', hε', hH'⟩ := H'
  -- the change of the chart
  have hτ := hc'.keepsMarks hc (by omega)
  have hσ := hc.keepsMarks hc' (by omega)
  have hmap {τ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hτ : KeepsMarks (size d.marks) τ) :
      ∃ t : C(Unmarked (size d.marks), Unmarked (size d.marks)), ∀ a, (t a : OnePoint ℂ) = τ a :=
    ⟨⟨fun a => ⟨τ a, fun j hj => a.2 j (τ.injective (hj.trans (hτ.natCast j).symm))⟩,
      (τ.continuous.comp continuous_subtype_val).subtype_mk _⟩, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := hmap hτ
  obtain ⟨s, hs⟩ := hmap hσ
  have hoff {τ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hτ : KeepsMarks (size d.marks) τ)
      {t : C(Unmarked (size d.marks), Unmarked (size d.marks))}
      (ht : ∀ a, (t a : OnePoint ℂ) = τ a) :
      ∃ κ : Path.Homotopic.Quotient (above _) (t (above _)), IsOff κ := by
    obtain ⟨z, hz, hz'⟩ := (hτ.halfPlane ((above (size d.marks) : OnePoint ℂ)) true).2
      ⟨Complex.I, rfl, by simp⟩
    exact exists_isOff (z := Complex.I) rfl ((ht _).trans hz) (by simpa using hz')
  obtain ⟨κ, hκ⟩ := hoff hτ ht
  obtain ⟨μ, hμ⟩ := hoff hσ hs
  obtain rfl : g = t.comp (g'.comp s) := ContinuousMap.ext fun a => Subtype.ext (by
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hg, ht, hg', hs]
    simp)
  have hword {b : Unmarked (size d.marks)} (x : FreeGroup (Fin (size d.marks)))
      (δ : Path.Homotopic.Quotient (above _) b) :
      κ.trans (((wordPath _ x).trans δ).map t) = (wordPath _ x).trans (κ.trans (δ.map t)) := by
    rw [map_trans, ← Path.Homotopic.Quotient.trans_assoc, hτ.map_wordPath hN ht hκ,
      Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨ε₁, hwall, hloop⟩ : ∃ ε₁ : Path.Homotopic.Quotient (above (size d.marks))
      (t.comp (g'.comp s) (above (size d.marks))),
      (∀ (x : FreeGroup (Fin (size d.marks))) {a : Unmarked (size d.marks)}
        (γ : Path.Homotopic.Quotient (above (size d.marks)) a)
        (δ : Path.Homotopic.Quotient (above (size d.marks)) (g' (s a))),
          ε'.trans ((μ.trans (γ.map s)).map g') = (wordPath _ x).trans δ →
            ε₁.trans (γ.map (t.comp (g'.comp s))) = (wordPath _ x).trans (κ.trans (δ.map t))) ∧
      ∀ w, ε₁.trans ((wordPath _ w).map (t.comp (g'.comp s))) =
        (wordPath _ (artinRepresentation _ β' w)).trans ε₁ := by
    have key (x : FreeGroup (Fin (size d.marks))) {a : Unmarked (size d.marks)}
        (γ : Path.Homotopic.Quotient (above (size d.marks)) a)
        (δ : Path.Homotopic.Quotient (above (size d.marks)) (g' (s a)))
        (h : ε'.trans ((μ.trans (γ.map s)).map g') = (wordPath _ x).trans δ) :
        (κ.trans ((ε'.trans (μ.map g')).map t)).trans (γ.map (t.comp (g'.comp s))) =
          (wordPath _ x).trans (κ.trans (δ.map t)) := by
      rw [← hword, ← h, Path.Homotopic.Quotient.map_comp, Path.Homotopic.Quotient.map_comp,
        map_trans _ _ g', ← Path.Homotopic.Quotient.trans_assoc ε',
        map_trans (ε'.trans (μ.map g')) ((γ.map s).map g') t]
      exact Path.Homotopic.Quotient.trans_assoc κ ((ε'.trans (μ.map g')).map t)
        (((γ.map s).map g').map t)
    refine ⟨_, key, fun w => key _ _ _ ?_⟩
    rw [hσ.map_wordPath hN hs hμ, map_trans, ← Path.Homotopic.Quotient.trans_assoc ε', hε',
      Path.Homotopic.Quotient.trans_assoc]
  obtain ⟨v, hv⟩ := wordPath_surjective (by omega) (ε.trans ε₁.symm)
  obtain rfl : ε = (wordPath _ v).trans ε₁ := by
    rw [hv, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have cancel {a : Unmarked (size d.marks)} {x x' y y' : FreeGroup (Fin (size d.marks))}
      {δ : Path.Homotopic.Quotient (above _) a} (h : (wordPath _ x).trans ((wordPath _ y).trans δ) =
        (wordPath _ x').trans ((wordPath _ y').trans δ)) :
      wordPath _ (x * y) = wordPath _ (x' * y') := by
    rw [← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
      ← wordPath_mul, ← wordPath_mul] at h
    have := congrArg (Path.Homotopic.Quotient.trans · δ.symm) h
    simpa only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl] using this
  refine ⟨v, fun w => ?_, fun q hq n hn => (wordPath_eq_iff (by omega)).1 ?_⟩
  · have h₁ := hε w
    rw [Path.Homotopic.Quotient.trans_assoc, hloop] at h₁
    refine (wordPath_eq_iff (by omega)).1 ?_
    rw [wordPath_mul, cancel h₁, ← wordPath_mul, mul_inv_cancel_right]
  have hT : 0 < (d.around q.1 q.2).length := List.length_pos_iff.2 hq
  obtain ⟨u, hu⟩ : ∃ u, (d.around q.1 q.2)[((0 : ℤ) % (d.around q.1 q.2).length).toNat]? = some u :=
    ⟨_, List.getElem?_eq_getElem (by simpa using hT)⟩
  obtain ⟨x, hx, h₁, h₂⟩ := exists_near (isInward_of_getElem? q hu).1
    fun x₀ hx₀ => (hH q x₀ hx₀).and (hH' q x₀ hx₀)
  obtain ⟨⟨y, hy, hfx⟩, hγ⟩ := h₁ 0 u hu hx
  obtain ⟨⟨y', hy', hfx'⟩, hγ'⟩ := h₂ 0 u hu hx
  -- the path to the wall and its images in both charts
  have him {c : d.sphere.Space ≃ₜ OnePoint ℂ} (hc : IsEquatorChart h c) {q : Puncture d.marks}
      {n u : ℕ} (hu : (d.around q.1 q.2)[n]? = some u) {x : d.sphere.Space}
      (hx : d.sphere.support x.1 = {(d.marks q.1)[q.2], u}) : ∃ z : ℂ, c x = z ∧ z.im ≠ 0 := by
    obtain ⟨z, hz, hz'⟩ := hc.mem_halfPlane_of_wall hu hx
    refine ⟨z, hz, ?_⟩
    split_ifs at hz'
    exacts [hz'.ne', hz'.ne]
  obtain ⟨z, hz, hz₀⟩ := him hc hu hx
  let a : Unmarked (size d.marks) :=
    ⟨c x, ne_of_mem_slit _ (i := 0) ⟨z, hz, fun h => (hz₀ h).elim⟩⟩
  have hsa : (s a : OnePoint ℂ) = c' x := by simp [hs, a]
  have hga' : (g' (s a) : OnePoint ℂ) = c' (f x) := by simp [hg', hsa]
  have hga : (t (g' (s a)) : OnePoint ℂ) = c (f x) := by simp [ht, hga']
  obtain ⟨γ, hγ₀⟩ := exists_isTurned q 0 (a := a) hz hz₀
  obtain ⟨w, hw, hw₀⟩ := him hc' hu hx
  obtain ⟨w', hw', hw₀'⟩ := him hc' hy' hfx'
  obtain ⟨δ, hδ⟩ := exists_isTurned (π q) (0 + r' q) (hga'.trans hw') hw₀'
  have e₁ := hwall _ _ _ (hγ' _ _ _ hsa (hσ.isTurned hN hs hμ hγ₀ (hsa.trans hw) hw₀) hδ)
  obtain ⟨z', hz', hz₀'⟩ := him hc hy hfx
  have hδ' := (hτ.isTurned hN ht hκ hδ (hga.trans hz') hz₀').zpow_trans (hlen q ▸ hT)
    (if (π q).1 then n else -n)
  rw [hlen, show 0 + r' q + (if (π q).1 then if (π q).1 then n else -n else
    -if (π q).1 then n else -n) * (d.around q.1 q.2).length = 0 + r q by
      rw [hn]; split_ifs <;> ring] at hδ'
  have e₂ := hγ a γ _ rfl hγ₀ hδ'
  rw [Path.Homotopic.Quotient.trans_assoc, e₁] at e₂
  rw [wordPath_mul, cancel e₂, ← wordPath_mul, (hπ q).1,
    mul_assoc, ← zpow_add]
  split_ifs <;> simp

/-- **Two ribbon braids of one map** differ by a braid that moves nothing on the sphere, and by the
turns that it makes. -/
theorem HasRibbonBraid.exists_isPush (H : HasRibbonBraid h f β π r)
    (H' : HasRibbonBraid h f β' π' r') : ∃ e, IsPush (β'⁻¹ * β) e ∧ ∀ q, d.around q.1 q.2 ≠ [] →
      r q = r' q + (if q.1 then -e (place q) else e (place q)) * (d.around q.1 q.2).length := by
  obtain ⟨rfl, hr⟩ := H.exists_eq_add H'
  have hβ : BraidGroup.toPerm _ β = BraidGroup.toPerm _ β' := Equiv.ext fun i => by
    obtain ⟨q, rfl⟩ := place_surjective _ i
    rw [← (H.1 q).2.2, (H'.1 q).2.2]
  have hn (q : Puncture d.marks) : ∃ n : ℤ, d.around q.1 q.2 ≠ [] →
      r q = r' q + n * (d.around q.1 q.2).length := by
    by_cases hq : d.around q.1 q.2 = []
    · exact ⟨0, fun h => (h hq).elim⟩
    · exact (hr q hq).imp fun _ h _ => h
  choose n hn using hn
  let e : Fin (size d.marks) → ℤ :=
    Fin.addCases (fun i => n ⟨false, i.rev⟩) fun i => -n ⟨true, i⟩
  have he (q : Puncture d.marks) : e (place q) = if q.1 then -n q else n q := by
    obtain ⟨_ | _, i⟩ := q
    · simp [e, place]
    · simp [e, place]
  obtain ⟨e', he', hp⟩ : ∃ e', (∀ q, d.around q.1 q.2 ≠ [] → e' (place q) = e (place q)) ∧
      IsPush (β'⁻¹ * β) e' := by
    by_cases hN : 2 ≤ size d.marks
    · obtain ⟨v, hv, hv'⟩ := H.exists_conj H' hN
      obtain ⟨e', h₁, h₂⟩ := exists_isPush_inv_mul (e := e) (v := v) hβ
        (s := {i | ∃ q, place q = i ∧ d.around q.1 q.2 ≠ []}) (by
          rintro _ ⟨q, rfl, hq⟩
          rw [← (H.1 q).2.2, he]
          exact hv' q hq _ (hn q hq)) fun i _ => hv _
      exact ⟨e', fun q hq => h₁ _ ⟨q, rfl, hq⟩, h₂⟩
    · refine ⟨e, fun _ _ => rfl, by rw [map_mul, map_inv, hβ, inv_mul_cancel], 1, fun i => ?_⟩
      have key {N : ℕ} (hN : N = 1) (x : FreeGroup (Fin N)) :
          x ∈ Subgroup.normalClosure {((List.finRange N).map FreeGroup.of).prod} := by
        subst hN
        induction x using FreeGroup.induction_on with
        | C1 => exact one_mem _
        | of i =>
          exact Subgroup.subset_normalClosure (by simp [Subsingleton.elim i 0, List.finRange_succ])
        | inv_of i h => exact inv_mem h
        | mul x y hx hy => exact mul_mem hx hy
      exact key (by have := i.2; omega) _
  refine ⟨e', hp, fun q hq => (hn q hq).trans ?_⟩
  rw [he' q hq, he]
  split_ifs <;> simp

end DefectTQFT.RTDefect

end
