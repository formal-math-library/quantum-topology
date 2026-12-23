import Canon.Lemmas.ComplementaryLemmas.ClaspedBasis.Composite

/-!
# What clasps kill in the Temperley–Lieb spider

For a sequence of clasps the webs that factor through fewer strands at one of the clasps span the
same subspace as the crossingless matchings with an arc whose two ends lie in one clasp.
-/

open Spider Spider.CrossinglessMatching

namespace ComplementaryLemmas.ClaspedBasis

/-- The numbers of points of the clasps of a clasp sequence. -/
def sizes (C : ClaspSeq (FreeMonoid Unit)) : List ℕ :=
  (FreeMonoid.toList (α := Clasp (FreeMonoid Unit)) C).map fun c => c.type.length

/-- The word under a clasp sequence has as many points as the clasps together. -/
theorem length_unclasp (C : ClaspSeq (FreeMonoid Unit)) :
    (ClaspSeq.unclasp C).length = (sizes C).sum := by
  have h (l : List (Clasp (FreeMonoid Unit))) :
      (l.map Clasp.type).prod.length = (l.map fun c => c.type.length).sum := by
    induction l with
    | nil => rfl
    | cons c l ih =>
      rw [List.map_cons, List.prod_cons, FreeMonoid.length_mul, ih, List.map_cons, List.sum_cons]
  exact (congrArg FreeMonoid.length (FreeMonoid.lift_apply _ _)).trans (h _)

/-- Two points lie in one clasp of a list exactly when the list splits at a clasp that holds
both. -/
theorem sameClasp_map_iff {α : Type*} (f : α → ℕ) (l : List α) (u v : ℕ) :
    SameClasp (l.map f) u v ↔ ∃ (l₁ l₂ : List α) (c : α), l₁ ++ [c] ++ l₂ = l ∧
      (l₁.map f).sum ≤ u ∧ (l₁.map f).sum ≤ v ∧ u < (l₁.map f).sum + f c ∧
        v < (l₁.map f).sum + f c := by
  constructor
  · rintro ⟨i, hi, h⟩
    rw [List.length_map] at hi
    refine ⟨l.take i, l.drop (i + 1), l[i], ?_, ?_⟩
    · rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
    · rwa [← List.map_take, ← List.map_take, List.take_succ_eq_append_getElem hi, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton] at h
  · rintro ⟨l₁, l₂, c, rfl, h⟩
    refine ⟨l₁.length, by simp, ?_⟩
    have h₁ : ((l₁ ++ [c] ++ l₂).map f).take l₁.length = l₁.map f := by
      rw [← List.map_take, List.append_assoc, List.take_left']
      rfl
    have h₂ : ((l₁ ++ [c] ++ l₂).map f).take (l₁.length + 1) = (l₁ ++ [c]).map f := by
      rw [← List.map_take, List.take_left']
      rw [List.length_append, List.length_singleton]
    rwa [h₁, h₂, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

/-- Two points lie in one clasp exactly when the clasp sequence splits at a clasp that holds
both. -/
theorem sameClasp_iff (C : ClaspSeq (FreeMonoid Unit)) (u v : ℕ) :
    SameClasp (sizes C) u v ↔ ∃ (A B : ClaspSeq (FreeMonoid Unit)) (c : Clasp (FreeMonoid Unit)),
      A * ClaspSeq.ofTypes [c.type] * B = C ∧
        (ClaspSeq.unclasp A).length ≤ u ∧ (ClaspSeq.unclasp A).length ≤ v ∧
        u < (ClaspSeq.unclasp A).length + c.type.length ∧
        v < (ClaspSeq.unclasp A).length + c.type.length := by
  simp only [length_unclasp]
  exact sameClasp_map_iff _ _ _ _

/-- The composite of webs is linear in either web. -/
theorem exists_linearMap_compose {S R : Type*} [Monoid S] [StarMul S] [CommRing R]
    (D : LinearSpiderData S R) (a b c : S) :
    ∃ f : D.W (a * b) →ₗ[R] D.W (star b * c) →ₗ[R] D.W (a * c), ∀ x y, D.compose x y = f x y :=
  ⟨(D.join _ _).compr₂ (D.rotate c a ∘ₗ D.stitch b (c * a) ∘ₗ
    (LinearEquiv.cast (R := R) (M := fun s => D.W s) (mul_assoc (b * star b) c a)).toLinearMap ∘ₗ
    D.rotate a (b * star b * c) ∘ₗ (LinearEquiv.cast (R := R) (M := fun s => D.W s)
      (by simp only [mul_assoc] : a * b * (star b * c) = a * (b * star b * c))).toLinearMap),
    fun _ _ => rfl⟩

variable {R : Type*} [CommRing R] (δ : R) (C : ClaspSeq (FreeMonoid Unit))

/-- Turning a basis web with the word `s b a` into one with the word `a s b` moves every arc by the
points of `a`. -/
theorem exists_turn (a s b : FreeMonoid Unit) {c : FreeMonoid Unit} (h : a * s * b = c)
    (m : CrossinglessMatching (s * (b * a)).length) :
    ∃ m' : CrossinglessMatching c.length,
      _root_.cast (congrArg (fun s => ((a1Spider R δ).W s : Type _)) (by rw [← mul_assoc, h]))
        ((a1Spider R δ).rotate (s * b) a (_root_.cast
          (congrArg (fun s => ((a1Spider R δ).W s : Type _)) (mul_assoc s b a).symm)
          (Finsupp.single m 1 : WebSpace R _))) = (Finsupp.single m' 1 : WebSpace R _) ∧
      ∀ u v, Joins m u v →
        Joins m' ((u + a.length) % c.length) ((v + a.length) % c.length) := by
  subst h
  refine ⟨((rotate^[a.length] (m.cast (congrArg _ (mul_assoc s b a).symm))).cast
    (by simp only [FreeMonoid.length_mul]; omega)), ?_, fun u v h => ?_⟩
  · erw [cast_single δ (mul_assoc s b a).symm, rotate_single, cast_single δ (mul_assoc a s b).symm]
    rw [cast_cast']
  · rw [joins_cast, show (a * s * b).length = (s * b * a).length by
      simp only [FreeMonoid.length_mul]; omega]
    exact ((joins_cast _ _ _ _).2 h).rotate_iterate _

/-- The webs of the Temperley–Lieb spider that are killed by the clasps of `C` are the combinations
of the crossingless matchings that have an arc with both ends in one clasp. -/
theorem claspKernel_eq_supported :
    (a1Spider R δ).claspKernel FreeMonoid.length C =
      Finsupp.supported R R {m : CrossinglessMatching (ClaspSeq.unclasp C).length |
        ¬ (m.cast (length_unclasp C)).IsClasped (sizes C)} := by
  have hK (m : CrossinglessMatching (ClaspSeq.unclasp C).length) :
      ¬ (m.cast (length_unclasp C)).IsClasped (sizes C) ↔
        ∃ u v, Joins m u v ∧ SameClasp (sizes C) u v := by
    simp only [IsClasped, not_forall, not_not]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, _, (joins_cast (length_unclasp C) m _ _).1 (joins_partner _ i), hi⟩
    · rintro ⟨u, v, h, hs⟩
      obtain ⟨hu, rfl⟩ := (joins_cast (length_unclasp C) m _ _).2 h
      exact ⟨⟨u, hu⟩, hs⟩
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro x ⟨A, B, c, h, w, ⟨t, ht, y, z, hw⟩, hx⟩
    rw [hx, hw]
    have hC : ClaspSeq.unclasp A * c.type * ClaspSeq.unclasp B = ClaspSeq.unclasp C := by
      rw [← h, map_mul, map_mul]; rfl
    obtain ⟨f, hf⟩ := exists_linearMap_compose (a1Spider R δ) c.type (star t)
      (ClaspSeq.unclasp B * ClaspSeq.unclasp A)
    let g := (LinearEquiv.cast (R := R) (M := fun s => (a1Spider R δ).W s)
      (show ClaspSeq.unclasp A * (c.type * ClaspSeq.unclasp B) = ClaspSeq.unclasp C by
        rw [← mul_assoc, hC])).toLinearMap ∘ₗ
      (a1Spider R δ).rotate (c.type * ClaspSeq.unclasp B) (ClaspSeq.unclasp A) ∘ₗ
      (LinearEquiv.cast (R := R) (M := fun s => (a1Spider R δ).W s)
        (mul_assoc c.type (ClaspSeq.unclasp B) (ClaspSeq.unclasp A)).symm).toLinearMap
    rw [hf]
    show g (f y z) ∈ Finsupp.supported R R _
    have hfg : f.compr₂ ((Finsupp.supported R R
        {m : CrossinglessMatching (ClaspSeq.unclasp C).length |
          ¬ (m.cast (length_unclasp C)).IsClasped (sizes C)}).mkQ ∘ₗ g) = 0 := by
      refine Finsupp.lhom_ext' fun m₁ => LinearMap.ext_ring ?_
      refine Finsupp.lhom_ext' fun m₂ => LinearMap.ext_ring ?_
      obtain ⟨e, w, hw, -, hw', -⟩ := exists_compose R m₁ m₂
      obtain ⟨m', hm₁, hm₂⟩ := exists_turn δ _ _ _ hC w
      have hgf : g (f (Finsupp.single m₁ 1 : WebSpace R _) (Finsupp.single m₂ 1 : WebSpace R _)) =
          (δ ^ e • Finsupp.single m' 1 : WebSpace R _) :=
        (congrArg g ((hf _ _).symm.trans (hw δ))).trans
          ((map_smul g _ _).trans (congrArg (δ ^ e • ·) hm₁))
      refine (Submodule.Quotient.mk_eq_zero _).2 ((congrArg (· ∈ Finsupp.supported R R _) hgf).mpr
        (Submodule.smul_mem _ _ (Finsupp.single_mem_supported R 1 ((hK m').2 ?_))))
      obtain ⟨u, v, huv, hu, hv⟩ := exists_joins_of_lt (not_le.1 ht) (m₁.cast (by
        rw [FreeMonoid.length_mul, length_star]))
      rw [joins_cast] at huv
      have hlt : c.type.length + (ClaspSeq.unclasp A).length ≤ (ClaspSeq.unclasp C).length := by
        rw [← hC]; simp only [FreeMonoid.length_mul]; omega
      refine ⟨_, _, hm₂ u v (hw' u v huv hu hv), (sameClasp_iff C _ _).2 ⟨A, B, c, h, ?_⟩⟩
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun₂ hfg y z)
  · rw [Finsupp.supported_eq_span_single]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨u, v, huv, hs⟩ := (hK m).1 hm
    obtain ⟨A, B, c, h, hu, hv, hu', hv'⟩ := (sameClasp_iff C u v).1 hs
    obtain ⟨i, hi, hi', hm'⟩ : ∃ i, (ClaspSeq.unclasp A).length ≤ i ∧
        i + 1 < (ClaspSeq.unclasp A).length + c.type.length ∧ Joins m i (i + 1) := by
      rcases lt_or_gt_of_ne huv.ne with hlt | hlt
      · obtain ⟨i, h₁, h₂, h₃⟩ := huv.exists_neighbours hlt
        exact ⟨i, by omega, by omega, h₃⟩
      · obtain ⟨i, h₁, h₂, h₃⟩ := huv.symm.exists_neighbours hlt
        exact ⟨i, by omega, by omega, h₃⟩
    have hC : ClaspSeq.unclasp A * c.type * ClaspSeq.unclasp B = ClaspSeq.unclasp C := by
      rw [← h, map_mul, map_mul]; rfl
    have hN : (c.type * (ClaspSeq.unclasp B * ClaspSeq.unclasp A)).length =
        (ClaspSeq.unclasp C).length := by
      rw [← hC]; simp only [FreeMonoid.length_mul]; omega
    have hA : (ClaspSeq.unclasp A).length + c.type.length ≤ (ClaspSeq.unclasp C).length := by
      rw [← hC]; simp only [FreeMonoid.length_mul]; omega
    have back {a n u : ℕ} (ha : a ≤ u) (hu : u < n) : (u + (n - a)) % n = u - a := by
      rw [show u + (n - a) = u - a + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hm₀ := hm'.rotate_iterate ((ClaspSeq.unclasp C).length - (ClaspSeq.unclasp A).length)
    rw [back hi (by omega), back (by omega) (by omega), Nat.sub_add_comm hi] at hm₀
    obtain ⟨t, y, z, ht, hyz⟩ := exists_compose_eq R (by omega)
      (CrossinglessMatching.cast hN.symm _) ((joins_cast _ _ _ _).2 hm₀)
    obtain ⟨m', hm₁, hm₂⟩ := exists_turn δ _ _ _ hC (CrossinglessMatching.cast hN.symm _)
    have e : m' = m := (ext_joins fun u v huv => by
      have h₁ := hm₂ _ _ ((joins_cast hN.symm _ _ _).2 (huv.rotate_iterate
        ((ClaspSeq.unclasp C).length - (ClaspSeq.unclasp A).length)))
      have cancel {u : ℕ} (hu : u < (ClaspSeq.unclasp C).length) :
          ((u + ((ClaspSeq.unclasp C).length - (ClaspSeq.unclasp A).length)) %
            (ClaspSeq.unclasp C).length + (ClaspSeq.unclasp A).length) %
              (ClaspSeq.unclasp C).length = u := by
        rw [Nat.mod_add_mod, add_assoc, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt hu]
      rwa [cancel huv.lt_left, cancel huv.lt_right] at h₁).symm
    rw [e] at hm₁
    exact Submodule.subset_span (M := (a1Spider R δ).W (ClaspSeq.unclasp C))
      ⟨A, B, c, h, _, ⟨t, not_le.2 ht, _, _, (hyz δ).symm⟩, hm₁.symm⟩

/-- A crossingless matching is killed by the clasps of `C` exactly when it has an arc with both
ends in one clasp. -/
theorem single_mem_claspKernel_iff [Nontrivial R]
    (m : CrossinglessMatching (ClaspSeq.unclasp C).length) :
    (Finsupp.single m 1 : WebSpace R _) ∈ (a1Spider R δ).claspKernel FreeMonoid.length C ↔
      ¬ (m.cast (length_unclasp C)).IsClasped (sizes C) := by
  rw [claspKernel_eq_supported]
  exact ⟨fun h => by_contra fun h' => one_ne_zero (Finsupp.single_eq_same.symm.trans
    ((Finsupp.mem_supported' R _).1 h m h')), fun h => Finsupp.single_mem_supported R 1 h⟩

/-- The crossingless matchings that are killed by the clasps of `C` span all that is killed. -/
theorem span_inter_claspKernel :
    Submodule.span R ({x : (a1Spider R δ).W (ClaspSeq.unclasp C) |
        ∃ m, x = (Finsupp.single m 1 : WebSpace R _)} ∩
          (a1Spider R δ).claspKernel FreeMonoid.length C) =
      (a1Spider R δ).claspKernel FreeMonoid.length C := by
  refine le_antisymm (Submodule.span_le.2 Set.inter_subset_right) ?_
  have h := claspKernel_eq_supported δ C
  rw [Finsupp.supported_eq_span_single] at h
  exact h.le.trans (Submodule.span_mono fun x hx => ⟨by
    obtain ⟨m, -, rfl⟩ := hx; exact ⟨m, rfl⟩, h.ge (Submodule.subset_span (M := WebSpace R _) hx)⟩)

end ComplementaryLemmas.ClaspedBasis
