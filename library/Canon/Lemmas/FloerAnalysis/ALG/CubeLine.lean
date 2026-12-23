/-
A line of three vertices of a cube of complexes is acyclic.
-/
import Canon.Lemmas.FloerAnalysis.ALG.CubeComplex
import Canon.Lemmas.FloerAnalysis.ALG.Triangle

/-!
# Lines of three vertices

In a cube of complexes let `A`, `B`, `C` be three sets of positions with no position of a later
one below one of an earlier one, and with convex union.  The components of the differential are
then the maps `f : A → B`, `g : B → C` and a null-homotopy `H : A → C` of `g f`, and if
`(a, b) ↦ H a + g b` is bijective from the homology of the cone of `f` to that of `C`, as the
detection lemma `FloerAnalysis.TriangleDetection` gives, then the union is acyclic
(`isAcyclic_of_cone`).  This is the iterated mapping cone of Ozsváth and Szabó.
-/

namespace FloerAnalysis.CubeComplex

open TriangleDetection Finsupp

variable {X P : Type*} [PartialOrder P] {pos : X → P}
  {d : (X →₀ ZMod 2) →ₗ[ZMod 2] (X →₀ ZMod 2)}
  (hmono : ∀ x y, d (Finsupp.single x 1) y ≠ 0 → pos x ≤ pos y)
include hmono

omit hmono [PartialOrder P] in
/-- A chain of the union of three parts is the sum of its parts. -/
theorem eq_sum_restrict {A B C : Set P} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {v : X →₀ ZMod 2}
    (hv : ∀ x, pos x ∉ A ∪ B ∪ C → v x = 0) :
    v = extend pos A (restrict pos A v) + extend pos B (restrict pos B v) +
      extend pos C (restrict pos C v) := by
  refine Finsupp.ext fun x => ?_
  have hin : ∀ D : Set P, pos x ∈ D → extend pos D (restrict pos D v) x = v x := fun D hD =>
    Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective (restrict pos D v) ⟨x, hD⟩
  rw [Finsupp.add_apply, Finsupp.add_apply]
  by_cases hA : pos x ∈ A
  · rw [hin A hA, extend_apply_of_notMem _ (Set.disjoint_left.1 hAB hA),
      extend_apply_of_notMem _ (Set.disjoint_left.1 hAC hA), add_zero, add_zero]
  rw [extend_apply_of_notMem _ hA, zero_add]
  by_cases hB : pos x ∈ B
  · rw [hin B hB, extend_apply_of_notMem _ (Set.disjoint_left.1 hBC hB), add_zero]
  rw [extend_apply_of_notMem _ hB, zero_add]
  by_cases hC : pos x ∈ C
  · rw [hin C hC]
  · rw [extend_apply_of_notMem _ hC, hv x (by simp [hA, hB, hC])]

/-- The three parts of the differential of a chain of a union of three parts, no position of a
later one lying below one of an earlier one. -/
theorem restrict_part_union {A B C : Set P} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, ¬ c ≤ a) (hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ c ≤ b)
    (v : {x // pos x ∈ A ∪ B ∪ C} →₀ ZMod 2) (a : {x // pos x ∈ A} →₀ ZMod 2)
    (b : {x // pos x ∈ B} →₀ ZMod 2) (c : {x // pos x ∈ C} →₀ ZMod 2)
    (ha : restrict pos A (extend pos (A ∪ B ∪ C) v) = a)
    (hb : restrict pos B (extend pos (A ∪ B ∪ C) v) = b)
    (hc : restrict pos C (extend pos (A ∪ B ∪ C) v) = c) :
    restrict pos A (extend pos (A ∪ B ∪ C) (part pos d (A ∪ B ∪ C) v)) = part pos d A a ∧
      restrict pos B (extend pos (A ∪ B ∪ C) (part pos d (A ∪ B ∪ C) v)) =
        component pos d A B a + part pos d B b ∧
      restrict pos C (extend pos (A ∪ B ∪ C) (part pos d (A ∪ B ∪ C) v)) =
        component pos d A C a + component pos d B C b + part pos d C c := by
  have dAB : Disjoint A B := Set.disjoint_left.2 fun x h h' => hAB x h x h' le_rfl
  have dAC : Disjoint A C := Set.disjoint_left.2 fun x h h' => hAC x h x h' le_rfl
  have dBC : Disjoint B C := Set.disjoint_left.2 fun x h h' => hBC x h x h' le_rfl
  subst ha hb hc
  have hres : ∀ D : Set P, D ⊆ (A ∪ B ∪ C) → ∀ z : {x // pos x ∈ D},
      restrict pos D (extend pos (A ∪ B ∪ C) (part pos d (A ∪ B ∪ C) v)) z = d (extend pos (A ∪ B ∪ C) v) z.1 :=
    fun D hD z => Finsupp.mapDomain_apply (f := Subtype.val) Subtype.val_injective
      (part pos d (A ∪ B ∪ C) v) ⟨z.1, hD z.2⟩
  have hsplit := eq_sum_restrict dAB dAC dBC (v := extend pos (A ∪ B ∪ C) v)
    fun x hx => extend_apply_of_notMem v hx
  have hz : ∀ (D E : Set P), (∀ a ∈ D, ∀ b ∈ E, ¬ b ≤ a) →
      ∀ (b : {x // pos x ∈ E} →₀ ZMod 2) (z : {x // pos x ∈ D}),
        d (extend pos E b) z.1 = 0 := fun D E h b z =>
    apply_eq_zero hmono fun x hx => extend_apply_of_notMem b fun hxE => h _ z.2 _ hxE hx
  refine ⟨Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_, Finsupp.ext fun z => ?_⟩
  · rw [hres A (fun _ h => Or.inl (Or.inl h)) z]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hz A B hAB, hz A C hAC,
      add_zero, add_zero]
    rfl
  · rw [hres B (fun _ h => Or.inl (Or.inr h)) z]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply, hz B C hBC, add_zero]
    rfl
  · rw [hres C (fun _ h => Or.inr h) z]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, Finsupp.add_apply, Finsupp.add_apply]
    rfl

/-- The identities that the square of the differential gives between the components on a line:
the component from `A` to `C` is a null-homotopy of the composite of the two others, and these
are chain maps. -/
theorem line_identities (hd : d ∘ₗ d = 0) {A B C : Set P} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, ¬ c ≤ a) (hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ c ≤ b)
    (hconv : (A ∪ B ∪ C).OrdConnected) :
    (∀ a, part pos d B (component pos d A B a) = component pos d A B (part pos d A a)) ∧
      (∀ b, part pos d C (component pos d B C b) = component pos d B C (part pos d B b)) ∧
      ∀ a, part pos d C (component pos d A C a) + component pos d A C (part pos d A a) =
        component pos d B C (component pos d A B a) := by
  have dAB : Disjoint A B := Set.disjoint_left.2 fun x h h' => hAB x h x h' le_rfl
  have dAC : Disjoint A C := Set.disjoint_left.2 fun x h h' => hAC x h x h' le_rfl
  have dBC : Disjoint B C := Set.disjoint_left.2 fun x h h' => hBC x h x h' le_rfl
  have r0 : ∀ (D E : Set P), Disjoint D E → ∀ u : {x // pos x ∈ E} →₀ ZMod 2,
      restrict pos D (extend pos E u) = 0 := fun D E h u =>
    Finsupp.ext fun z => extend_apply_of_notMem u (Set.disjoint_left.1 h z.2)
  have twice : ∀ a b, part pos d B (component pos d A B a + part pos d B b) +
      component pos d A B (part pos d A a) = 0 ∧
      component pos d A C (part pos d A a) +
        component pos d B C (component pos d A B a + part pos d B b) +
          part pos d C (component pos d A C a + component pos d B C b) = 0 := by
    intro a b
    set U := A ∪ B ∪ C with hU
    set v := restrict pos U (extend pos A a + extend pos B b) with hv
    have hw : extend pos U v = extend pos A a + extend pos B b := extend_restrict fun x hx => by
      rw [Finsupp.add_apply, extend_apply_of_notMem a fun h => hx (Or.inl (Or.inl h)),
        extend_apply_of_notMem b fun h => hx (Or.inl (Or.inr h)), add_zero]
    obtain ⟨k1, k2, k3⟩ := restrict_part_union hmono hAB hAC hBC v a b 0
      (by show _ = _; rw [hw, map_add, restrict_extend, r0 A B dAB, add_zero])
      (by show _ = _; rw [hw, map_add, restrict_extend, r0 B A dAB.symm, zero_add])
      (by show _ = _; rw [hw, map_add, r0 C A dAC.symm, r0 C B dBC.symm, add_zero])
    obtain ⟨-, l2, l3⟩ := restrict_part_union hmono hAB hAC hBC (part pos d U v) _ _ _ k1 k2 k3
    rw [part_part hmono hd, map_zero, map_zero] at l2 l3
    simp only [map_zero, add_zero] at l3
    exact ⟨by rw [add_comm]; exact l2.symm, l3.symm⟩
  refine ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩
  · have h := (twice a 0).1
    simp only [map_zero, add_zero] at h
    linear_combination (norm := module) h -
      ZModModule.add_self (component pos d A B (part pos d A a))
  · have h := (twice 0 b).2
    simp only [map_zero, zero_add] at h
    linear_combination (norm := module) h -
      ZModModule.add_self (component pos d B C (part pos d B b))
  · have h := (twice a 0).2
    simp only [map_zero, add_zero] at h
    linear_combination (norm := module) h -
      ZModModule.add_self (component pos d B C (component pos d A B a))

/-- **A line of three vertices is acyclic**: if the two-step cone computes the third part, in
elementwise form, every cycle of the union of the three parts is a boundary. -/
theorem isAcyclic_of_cone {A B C : Set P} (hAB : ∀ a ∈ A, ∀ b ∈ B, ¬ b ≤ a)
    (hAC : ∀ a ∈ A, ∀ c ∈ C, ¬ c ≤ a) (hBC : ∀ b ∈ B, ∀ c ∈ C, ¬ c ≤ b)
    (hd : d ∘ₗ d = 0) (hconv : (A ∪ B ∪ C).OrdConnected)
    (hinj : ∀ p, coneDifferential (part pos d A) (part pos d B) (component pos d A B) p = 0 →
      component pos d A C p.1 + component pos d B C p.2 ∈ LinearMap.range (part pos d C) →
      p ∈ LinearMap.range
        (coneDifferential (part pos d A) (part pos d B) (component pos d A B)))
    (hsurj : ∀ c, part pos d C c = 0 → ∃ p,
      coneDifferential (part pos d A) (part pos d B) (component pos d A B) p = 0 ∧
        c + (component pos d A C p.1 + component pos d B C p.2) ∈
          LinearMap.range (part pos d C)) :
    IsAcyclic pos d (A ∪ B ∪ C) := by
  have dAB : Disjoint A B := Set.disjoint_left.2 fun x h h' => hAB x h x h' le_rfl
  have dAC : Disjoint A C := Set.disjoint_left.2 fun x h h' => hAC x h x h' le_rfl
  have dBC : Disjoint B C := Set.disjoint_left.2 fun x h h' => hBC x h x h' le_rfl
  obtain ⟨-, hg, hA⟩ := line_identities hmono hd hAB hAC hBC hconv
  set U := A ∪ B ∪ C with hU
  have key := restrict_part_union hmono hAB hAC hBC
  rw [← hU] at key
  intro v hv
  rw [LinearMap.mem_ker] at hv
  obtain ⟨k1, k2, k3⟩ := key v _ _ _ rfl rfl rfl
  rw [hv, map_zero] at k1 k2 k3
  simp only [map_zero] at k1 k2 k3
  set a := restrict pos A (extend pos U v)
  set b := restrict pos B (extend pos U v)
  set c := restrict pos C (extend pos U v)
  obtain ⟨⟨a', b'⟩, hp⟩ := hinj (a, b) (by simp [← k1, ← k2])
    ⟨c, by
      change part pos d C c = component pos d A C a + component pos d B C b
      linear_combination (norm := module) -k3 -
        ZModModule.add_self (component pos d A C a + component pos d B C b)⟩
  rw [coneDifferential_apply, Prod.mk.injEq] at hp
  obtain ⟨hpa, hpb⟩ := hp
  dsimp only at hpa hpb
  have hcyc : part pos d C (c + (component pos d A C a' + component pos d B C b')) = 0 := by
    have h := cone_map hg hA (a', b')
    dsimp only at h
    rw [hpa, hpb] at h
    rw [map_add, h]
    linear_combination (norm := module) -k3
  obtain ⟨⟨pa, pb⟩, hpc, e, he⟩ := hsurj _ hcyc
  rw [coneDifferential_apply, Prod.mk_eq_zero] at hpc
  obtain ⟨hpc1, hpc2⟩ := hpc
  dsimp only at hpc1 hpc2 he
  have hoff : ∀ (D : Set P) (u : {x // pos x ∈ D} →₀ ZMod 2), D ⊆ U →
      ∀ x, pos x ∉ U → extend pos D u x = 0 := fun D u hD x hx =>
    extend_apply_of_notMem u fun h => hx (hD h)
  set w := restrict pos U (extend pos A (a' + pa) + extend pos B (b' + pb) + extend pos C e)
  have hw : extend pos U w = extend pos A (a' + pa) + extend pos B (b' + pb) + extend pos C e :=
    extend_restrict fun x hx => by
      rw [Finsupp.add_apply, Finsupp.add_apply, hoff A _ (fun _ h => Or.inl (Or.inl h)) x hx,
        hoff B _ (fun _ h => Or.inl (Or.inr h)) x hx, hoff C _ (fun _ h => Or.inr h) x hx]
      simp
  have r0 : ∀ (D E : Set P), Disjoint D E → ∀ u : {x // pos x ∈ E} →₀ ZMod 2,
      restrict pos D (extend pos E u) = 0 := fun D E h u =>
    Finsupp.ext fun z => extend_apply_of_notMem u (Set.disjoint_left.1 h z.2)
  obtain ⟨j1, j2, j3⟩ := key w (a' + pa) (b' + pb) e
    (by rw [hw, map_add, map_add, restrict_extend, r0 A B dAB, r0 A C dAC, add_zero, add_zero])
    (by rw [hw, map_add, map_add, restrict_extend, r0 B A dAB.symm, r0 B C dBC, add_zero,
      zero_add])
    (by rw [hw, map_add, map_add, restrict_extend, r0 C A dAC.symm, r0 C B dBC.symm, add_zero,
      zero_add])
  refine ⟨w, ?_⟩
  have h1 := eq_sum_restrict dAB dAC dBC (v := extend pos U (part pos d U w))
    fun x hx => extend_apply_of_notMem _ hx
  have h2 := eq_sum_restrict dAB dAC dBC (v := extend pos U v)
    fun x hx => extend_apply_of_notMem v hx
  have ja : part pos d A (a' + pa) = a := by rw [map_add, hpa, hpc1, add_zero]
  have jb : component pos d A B (a' + pa) + part pos d B (b' + pb) = b := by
    rw [map_add, map_add]
    linear_combination (norm := module) hpb + hpc2
  have jc : component pos d A C (a' + pa) + component pos d B C (b' + pb) +
      part pos d C e = c := by
    rw [map_add, map_add, he]
    linear_combination (norm := module)
      ZModModule.add_self (component pos d A C a') + ZModModule.add_self (component pos d B C b')
        + ZModModule.add_self (component pos d A C pa + component pos d B C pb)
  rw [j1, j2, j3, ja, jb, jc, ← h2] at h1
  simpa [restrict_extend] using congrArg (restrict pos U) h1

end FloerAnalysis.CubeComplex
