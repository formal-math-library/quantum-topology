/-
Coverings of the orthoscheme complex of the braid group have sections.
-/
import Canon.Lemmas.Braid.OrthoschemeComplex.Proper
import Canon.Lemmas.Geometry.OrthoschemeComplex.SimplexLift

/-!
# Sections of coverings of the orthoscheme complex of the braid group

A covering map onto the complex has one section over each simplex through a given point. Carrying
a point above a vertex along the edges of simple elements is multiplicative on the triangles of
simple elements, so it extends to the braid group and gives lifts of all vertices that fit the
sections over the simplices. So a covering map has a continuous section through each point.

## Main results

* `Braid.OrthoschemeComplex.triangle_mem_faces`: the triangle of two simple elements with simple
  product.
* `Braid.OrthoschemeComplex.exists_carry`: the carrying along the edges.
* `Braid.OrthoschemeComplex.exists_continuous_section`: the section of a covering map.
-/

open Set Geometry.OrthoschemeComplex

namespace Braid.OrthoschemeComplex

variable {n : ℕ}

/-- The vertices `x`, `x * s`, `x * s * t` of two simple elements with simple product form a
simplex. -/
theorem triangle_mem_faces [DecidableEq (BraidGroup n)] (x : BraidGroup n) {s t : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) (ht : t ∈ bandSubmonoid n)
    (hst : s * t ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ({x, x * s, x * s * t} : Finset (BraidGroup n)) ∈ (dualComplex n).faces := by
  have h1 : dualPrefixLE x (x * s) := by
    rw [dualPrefixLE, inv_mul_cancel_left]; exact hs.1
  have h2 : dualPrefixLE (x * s) (x * s * t) := by
    rwa [dualPrefixLE, inv_mul_cancel_left]
  have h3 := dualPrefixLE_trans h1 h2
  refine ⟨fun a ha b hb => ?_, x, by simp, x * s * t, by simp, fun a ha => ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      simp [dualPrefixLE_refl, h1, h2, h3]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [dualPrefixLE_refl, h1, h2, h3]
  · simpa [mul_assoc] using hst

/-- The edge of a simple element is a simplex. -/
theorem pair_mem_faces [DecidableEq (BraidGroup n)] (x : BraidGroup n) {s : BraidGroup n}
    (hs : s ∈ Garside.simples (bandGenerators n) (dualGarside n)) :
    ({x, x * s} : Finset (BraidGroup n)) ∈ (dualComplex n).faces := by
  simpa using triangle_mem_faces x hs (one_mem _) (by rwa [mul_one])

variable {E : Type*} [TopologicalSpace E] {p : E → OrthoschemeComplex n}

/-- The carrying of the points above the vertices: an action on the right that agrees along the
edges with the sections over the simplices. -/
theorem exists_carry (hp : IsCoveringMap p) :
    ∃ π : BraidGroup n → E → E,
      (∀ g h w x, p w = vertex (dualComplex n) dualRank x →
        π (g * h) w = π h (π g w) ∧ p (π g w) = vertex (dualComplex n) dualRank (x * g)) ∧
      ∀ t ∈ (dualComplex n).faces, ∀ f : OrthoschemeComplex n → E,
        ContinuousOn f {q | q.weight.support ⊆ t} →
        (∀ q, q.weight.support ⊆ t → p (f q) = q) → ∀ x ∈ t, ∀ y ∈ t,
        x⁻¹ * y ∈ Garside.simples (bandGenerators n) (dualGarside n) →
          π (x⁻¹ * y) (f (vertex (dualComplex n) dualRank x)) =
            f (vertex (dualComplex n) dualRank y) := by
  classical
  set S := Garside.simples (bandGenerators n) (dualGarside n)
  let o : BraidGroup n → OrthoschemeComplex n := vertex (dualComplex n) dualRank
  have hsupp : ∀ {x : BraidGroup n} {t : Finset (BraidGroup n)}, x ∈ t →
      (o x).weight.support ⊆ t := fun {x t} hx => by simpa [o] using hx
  have hoinj : Function.Injective o := fun x y h => by
    have := congrArg (fun q : OrthoschemeComplex n => q.weight.support) h
    simpa [o] using this
  have hlift : ∀ {t : Finset (BraidGroup n)}, t ∈ (dualComplex n).faces → ∀ {e : E},
      (p e).weight.support ⊆ t → ∃ f : OrthoschemeComplex n → E,
        ContinuousOn f {q | q.weight.support ⊆ t} ∧
          (∀ q, q.weight.support ⊆ t → p (f q) = q) ∧ f (p e) = e := fun ht _ he =>
    exists_continuousOn_lift (K := dualComplex n) (rank := dualRank)
      (fun _ => injOn_dualRank) hp ht he
  let W := {w : E // ∃ x, p w = o x}
  have : ∀ s ∈ S, ∀ w : W, ∃ (w' : W) (x : BraidGroup n) (f : OrthoschemeComplex n → E),
      ContinuousOn f {q | q.weight.support ⊆ ({x, x * s} : Finset _)} ∧
        (∀ q, q.weight.support ⊆ ({x, x * s} : Finset _) → p (f q) = q) ∧
        p w.1 = o x ∧ f (o x) = w.1 ∧ f (o (x * s)) = w'.1 := by
    intro s hs w
    obtain ⟨x, hx⟩ := w.2
    obtain ⟨f, hf, hpf, hfe⟩ := hlift (pair_mem_faces x hs)
      (e := w.1) (by rw [hx]; exact hsupp (by simp))
    exact ⟨⟨f (o (x * s)), x * s, hpf _ (hsupp (by simp))⟩, x, f, hf, hpf, hx, hx ▸ hfe, rfl⟩
  choose T X F hTc hTs hTw hTx hTy using this
  have hstep : ∀ (t) (_ : t ∈ (dualComplex n).faces) (f : OrthoschemeComplex n → E),
      ContinuousOn f {q | q.weight.support ⊆ t} →
      (∀ q, q.weight.support ⊆ t → p (f q) = q) → ∀ x ∈ t, ∀ s (hs : s ∈ S), x * s ∈ t →
        ∀ w : W, w.1 = f (o x) → (T s hs w).1 = f (o (x * s)) := by
    intro t ht f hf hpf x hx s hs hxs w hw
    obtain rfl : X s hs w = x :=
      hoinj ((hTw s hs w).symm.trans (by rw [hw]; exact hpf _ (hsupp hx)))
    have hsub : ({X s hs w, X s hs w * s} : Finset _) ⊆ t := by
      simp [Finset.insert_subset_iff, hx, hxs]
    rw [← hTy s hs w]
    exact eqOn_lift (K := dualComplex n) (rank := dualRank) hp (pair_mem_faces _ hs) (hTc s hs w)
      (hf.mono fun q hq => hq.trans hsub) (hTs s hs w) (fun q hq => hpf q (hq.trans hsub))
      (hsupp (by simp)) ((hTx s hs w).trans hw) (hsupp (by simp))
  have hvert : ∀ s (hs : s ∈ S) (w : W) x, p w.1 = o x → p (T s hs w).1 = o (x * s) :=
    fun s hs w x hx => by
    obtain rfl : X s hs w = x := hoinj ((hTw s hs w).symm.trans hx)
    rw [← hTy s hs w]
    exact hTs s hs w _ (hsupp (by simp))
  have hbij : ∀ s (hs : s ∈ S), Function.Bijective (T s hs) := by
    intro s hs
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have hXa := hvert s hs a _ (hTw s hs a)
      rw [hab, hvert s hs b _ (hTw s hs b)] at hXa
      have hX : X s hs b = X s hs a := mul_right_cancel (hoinj hXa)
      have hb := hTc s hs b
      have hb' := hTs s hs b
      have hbx := hTx s hs b
      have hby := hTy s hs b
      rw [hX] at hb hb' hbx hby
      refine Subtype.ext ?_
      rw [← hTx s hs a, ← hbx]
      exact eqOn_lift (K := dualComplex n) (rank := dualRank) hp (pair_mem_faces _ hs)
        (hTc s hs a) hb (hTs s hs a) hb' (a := o (X s hs a * s)) (hsupp (by simp))
        ((hTy s hs a).trans ((congrArg Subtype.val hab).trans hby.symm)) (hsupp (by simp))
    · obtain ⟨y, hy⟩ := b.2
      obtain ⟨f, hf, hpf, hfe⟩ := hlift (pair_mem_faces (y * s⁻¹) hs)
        (e := b.1) (by rw [hy]; exact hsupp (by simp [mul_assoc]))
      refine ⟨⟨f (o (y * s⁻¹)), y * s⁻¹, hpf _ (hsupp (by simp))⟩, Subtype.ext ?_⟩
      rw [hstep _ (pair_mem_faces (y * s⁻¹) hs) f hf hpf _ (by simp) s hs (by simp) _ rfl,
        inv_mul_cancel_right, ← hy, hfe]
  let P : BraidGroup n → Equiv.Perm W := fun s =>
    if hs : s ∈ S then (Equiv.ofBijective _ (hbij s hs)).symm else 1
  have hP : ∀ s (hs : s ∈ S) w, (P s)⁻¹ w = T s hs w := fun s hs w => by
    simp [P, hs, Equiv.Perm.inv_def]
  have hmul : ∀ s ∈ S, ∀ t ∈ S, s * t ∈ S → P s * P t = P (s * t) := by
    intro s hs t ht hst
    refine inv_injective (Equiv.ext fun w => Subtype.ext ?_)
    rw [mul_inv_rev, Equiv.Perm.mul_apply, hP s hs, hP t ht, hP _ hst]
    obtain ⟨x, hx⟩ := w.2
    obtain ⟨f, hf, hpf, hfe⟩ := hlift (triangle_mem_faces x hs ht.1 hst)
      (e := w.1) (by rw [hx]; exact hsupp (by simp))
    have hw : w.1 = f (o x) := by rw [← hx, hfe]
    have hF := triangle_mem_faces x hs ht.1 hst
    have h1 := hstep _ hF f hf hpf x (by simp) s hs (by simp) w hw
    rw [hstep _ hF f hf hpf (x * s) (by simp) t ht (by simp) _ h1,
      hstep _ hF f hf hpf x (by simp) _ hst (by simp [mul_assoc]) w hw, mul_assoc]
  obtain ⟨φ, hφ⟩ := DualGarside.exists_hom_eqOn_simples P hmul
  have hφv : ∀ g (w : W) x, p w.1 = o x → p ((φ g)⁻¹ w).1 = o (x * g) := by
    intro g
    have hg : g ∈ Subgroup.closure (bandGenerators n) :=
      DualGarside.closure_bandGenerators_eq_top n ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem s hs =>
      obtain ⟨t, u, hut, rfl⟩ := hs
      intro w x hx
      rw [hφ (dual_band_mem_simples hut), hP _ (dual_band_mem_simples hut)]
      exact hvert _ _ w x hx
    | one => intro w x hx; simpa using hx
    | mul a b _ _ iha ihb =>
      intro w x hx
      rw [map_mul, mul_inv_rev, Equiv.Perm.mul_apply, ← mul_assoc]
      exact ihb _ _ (iha w x hx)
    | inv a _ iha =>
      intro w x hx
      obtain ⟨y, hy⟩ := (φ a w).2
      have h := iha (φ a w) y hy
      rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply, hx] at h
      rw [map_inv, inv_inv, hy, hoinj h, mul_inv_cancel_right]
  refine ⟨fun g w => if h : ∃ x, p w = o x then ((φ g)⁻¹ ⟨w, h⟩).1 else w,
    fun g h w x hx => ?_, fun t ht f hf hpf x hx y hy hs => ?_⟩
  · have hw : ∃ x, p w = o x := ⟨x, hx⟩
    have hv := hφv g ⟨w, hw⟩ x hx
    simp only [dif_pos hw]
    refine ⟨?_, hv⟩
    rw [dif_pos ⟨_, hv⟩, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  · have hw : ∃ z, p (f (o x)) = o z := ⟨x, hpf _ (hsupp hx)⟩
    refine (dif_pos hw).trans ?_
    rw [hφ hs, hP _ hs, hstep t ht f hf hpf x hx _ hs (by simpa using hy) ⟨_, hw⟩ rfl,
      mul_inv_cancel_left]

/-- A covering map onto the orthoscheme complex of the braid group has a continuous section
through each point. -/
theorem exists_continuous_section (hp : IsCoveringMap p) (e : E) :
    ∃ s : OrthoschemeComplex n → E, Continuous s ∧ (∀ q, p (s q) = q) ∧ s (p e) = e := by
  classical
  have : Nonempty E := ⟨e⟩
  obtain ⟨π, hπ, hstep⟩ := exists_carry hp
  let o : BraidGroup n → OrthoschemeComplex n := vertex (dualComplex n) dualRank
  have hsupp : ∀ {x : BraidGroup n} {t : Finset (BraidGroup n)}, x ∈ t →
      (o x).weight.support ⊆ t := fun {x t} hx => by simpa [o] using hx
  obtain ⟨-, v, hv, -⟩ := id (p e).support_mem
  obtain ⟨f₀, hf₀, hpf₀, hf₀e⟩ := exists_continuousOn_lift (K := dualComplex n) (rank := dualRank)
    (fun _ => injOn_dualRank) hp (p e).support_mem (e := e) subset_rfl
  have hε : p (f₀ (o v)) = o v := hpf₀ _ (hsupp hv)
  set L : BraidGroup n → E := fun x => π (v⁻¹ * x) (f₀ (o v)) with hL
  have hLv : ∀ x, p (L x) = o x := fun x => by
    rw [hL, (hπ (v⁻¹ * x) 1 _ v hε).2, mul_inv_cancel_left]
  have key : ∀ t ∈ (dualComplex n).faces, ∃ f : OrthoschemeComplex n → E,
      ContinuousOn f {q | q.weight.support ⊆ t} ∧
      (∀ q, q.weight.support ⊆ t → p (f q) = q) ∧ ∀ x ∈ t, f (o x) = L x := by
    intro t ht
    obtain ⟨-, a, ha, b, -, hbet, hab⟩ := id ht
    obtain ⟨f, hf, hpf, hfe⟩ := exists_continuousOn_lift (K := dualComplex n) (rank := dualRank)
      (fun _ => injOn_dualRank) hp ht (e := L a) (by rw [hLv]; exact hsupp ha)
    rw [hLv] at hfe
    refine ⟨f, hf, hpf, fun x hx => ?_⟩
    have hs := mem_simples_of_between hab (dualPrefixLE_refl a) (hbet x hx).1 (hbet x hx).2
    rw [← hstep t ht f hf hpf a ha x hx hs, hfe, hL, ← (hπ _ _ _ v hε).1]
    group
  choose! f hf hpf hfL using key
  have hag : ∀ t ∈ (dualComplex n).faces, ∀ q : OrthoschemeComplex n, q.weight.support ⊆ t →
      f q.weight.support q = f t q := fun t ht q hq => by
    obtain ⟨-, x, hx, -⟩ := id q.support_mem
    exact eqOn_lift (K := dualComplex n) (rank := dualRank) hp q.support_mem
      (hf _ q.support_mem) ((hf t ht).mono fun r hr => hr.trans hq) (hpf _ q.support_mem)
      (fun r hr => hpf t ht r (hr.trans hq)) (hsupp hx)
      ((hfL _ q.support_mem x hx).trans (hfL t ht x (hq hx)).symm) (Finset.Subset.refl _)
  refine ⟨fun q => f q.weight.support q, continuous_iff_continuousAt.2 fun q => ?_,
    fun q => hpf _ q.support_mem q subset_rfl, ?_⟩
  · let _ : EMetricSpace (OrthoschemeComplex n) :=
      { (inferInstance : PseudoEMetricSpace (OrthoschemeComplex n)) with
        eq_of_edist_eq_zero := eq_of_edist_eq_zero }
    obtain ⟨A, hA⟩ := exists_finite_support_subset q 1
    refine (?_ : ContinuousOn _ {r : OrthoschemeComplex n | r.weight.support ⊆ A}).continuousAt
      (Filter.mem_of_superset (Metric.eball_mem_nhds q one_pos) fun r hr => hA r ?_)
    · have hU : {r : OrthoschemeComplex n | r.weight.support ⊆ A} =
          ⋃ t : (A.powerset.filter (· ∈ (dualComplex n).faces) : Finset _),
            {r : OrthoschemeComplex n | r.weight.support ⊆ t.1} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, Finset.mem_filter,
          Finset.mem_powerset, exists_prop]
        exact ⟨fun h => ⟨_, ⟨h, r.support_mem⟩, subset_rfl⟩, fun ⟨t, ht, hr⟩ => hr.trans ht.1⟩
      rw [hU]
      exact (locallyFinite_of_finite _).continuousOn_iUnion
        (fun t => isClosed_setOf_support_subset (fun _ => injOn_dualRank) t.1)
        fun t => (hf t.1 (Finset.mem_filter.1 t.2).2).congr fun r hr =>
          hag t.1 (Finset.mem_filter.1 t.2).2 r hr
    · rw [ENNReal.ofReal_one, edist_comm]
      exact hr.le
  · have h0 : f (p e).weight.support (o v) = f₀ (o v) := by
      rw [hfL _ (p e).support_mem v hv, hL]
      have h1 := hstep _ (p e).support_mem f₀ hf₀ hpf₀ v hv v hv
        (by simpa using dual_one_mem_simples n)
      simpa using h1
    exact (eqOn_lift (K := dualComplex n) (rank := dualRank) hp (p e).support_mem
      (hf _ (p e).support_mem) hf₀ (hpf _ (p e).support_mem) hpf₀ (hsupp hv) h0
      (Finset.Subset.refl _)).trans hf₀e

end Braid.OrthoschemeComplex
