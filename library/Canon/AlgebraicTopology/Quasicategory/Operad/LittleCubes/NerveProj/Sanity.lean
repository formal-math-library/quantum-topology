import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes.NerveProj

/-!
# Tests of the projection of the little cubes category

Values on objects and morphisms, active maps, compatibility with `BTop k`, and the case `k = 0`.
-/

open CategoryTheory Simplicial Opposite

namespace Operad.LittleCubesTensor.Sanity

/-- On objects, `⟨n⟩ ↦ ⟨n⟩`.
See more: Lurie, Higher Algebra, p. 759 (after Definition 5.1.0.2).
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem forget_obj (k n : ℕ) : (forget k).obj n = FinPointed.of n := rfl

/-- On morphisms, `(α, (f_j)_j) ↦ α`.
See more: Lurie, Higher Algebra, p. 759 (after Definition 5.1.0.2).
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem forget_map_some (k m n : ℕ)
    (f : (show LittleCubesTensor k from m) ⟶ (show LittleCubesTensor k from n)) (a : Fin m) :
    ((forget k).map f).hom.toFun (some a) = ((f : Hom k m n).1 a).map Prod.fst := rfl

/-- A morphism of `tE⊗_k` is active (the library's `activeMorphisms`) iff its image in
`Fin∗` is active in the sense of HA Definition 2.1.2.1 (`f⁻¹{∗} = {∗}`).
See more: Lurie, Higher Algebra, Definition 2.1.2.1.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem activeMorphisms_iff (k m n : ℕ)
    (f : (show LittleCubesTensor k from m) ⟶ (show LittleCubesTensor k from n)) :
    activeMorphisms k f ↔ FinPointed.IsActive ((forget k).map f) := by
  constructor
  · intro hf o ho
    rcases o with _ | a
    · rfl
    · exact absurd (Option.map_eq_none_iff.1 ho) (hf a)
  · intro hf a ha
    have := hf (some a) (Option.map_eq_none_iff.2 ha)
    exact Option.some_ne_none a this

/-- `forget k` is the composite of `tE⊗_k → BTop(k)⊗` (through a chosen homeomorphism
`ℝ^k ≃ 2^k`, HA Remark 5.4.2.3: an inclusion `E⊗_k → BTop(k)⊗`) with the projection
`BTop(k)⊗ → Fin∗`.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem toBTop_comp_proj (k : ℕ) (h : EuclideanSpace ℝ (Fin k) ≃ₜ LittleCube.unitBox k) :
    LittleCubesTensor.toBTop h ⋙ wideSubcategoryInclusion _ ⋙
      Amalg.proj (Topology.BTop k) = forget k := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun m n f ↦ heq_of_eq ?_
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_))
  rcases o with _ | a
  · rfl
  change (((f : Hom k m n).1 a).map _).map Sigma.fst = ((f : Hom k m n).1 a).map Prod.fst
  rcases (f : Hom k m n).1 a with _ | ⟨j, c⟩ <;> rfl

/-- `k = 0`: `tE⊗_0 → Fin∗` is faithful (half of HA Example 5.1.0.6).
See more: Lurie, Higher Algebra, Example 5.1.0.6.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem forget_zero_faithful : (forget 0).Faithful where
  map_injective {m n} f g hfg := by
    refine Subtype.ext (funext fun a ↦ ?_)
    have h := congrArg (fun φ : (forget 0).obj m ⟶ (forget 0).obj n ↦ φ.hom.toFun (some a)) hfg
    change ((f : Hom 0 m n).1 a).map Prod.fst = ((g : Hom 0 m n).1 a).map Prod.fst at h
    rcases hf : (f : Hom 0 m n).1 a with _ | ⟨i, c⟩ <;>
      rcases hg : (g : Hom 0 m n).1 a with _ | ⟨j, d⟩ <;> rw [hf, hg] at h <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h ⊢
    obtain rfl := h
    exact Prod.ext rfl (LittleCube.ext (funext fun x ↦ x.elim0) (funext fun x ↦ x.elim0))

/-- `k = 0`: the image of `tE⊗_0 → Fin∗` is the injective morphisms of `Fin∗`, read as in
HA Example 2.1.1.19 (`Fin∗^inj`: `f⁻¹{i}` has at most one element for `1 ≤ i ≤ n`), the other
half of HA Example 5.1.0.6.
See more: Lurie, Higher Algebra, Example 5.1.0.6; Example 2.1.1.19.
Catalogue: ht-def-operad-of-little-k-cubes. -/
theorem forget_zero_image (m n : ℕ) (φ : FinPointed.of m ⟶ FinPointed.of n) :
    (∃ f : (show LittleCubesTensor 0 from m) ⟶ (show LittleCubesTensor 0 from n),
      (forget 0).map f = φ) ↔
      ∀ (a b : Fin m) (i : Fin n), φ.hom.toFun (some a) = some i →
        φ.hom.toFun (some b) = some i → a = b := by
  constructor
  · rintro ⟨f, rfl⟩ a b i ha hb
    change ((f : Hom 0 m n).1 a).map Prod.fst = some i at ha
    change ((f : Hom 0 m n).1 b).map Prod.fst = some i at hb
    by_contra hab
    obtain ⟨⟨j, c⟩, hfa, hj⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨⟨j', d⟩, hfb, hj'⟩ := Option.map_eq_some_iff.1 hb
    have hjj : j' = j := hj'.trans hj.symm
    rw [hjj] at hfb
    have hc : (fun x : Fin 0 ↦ (0 : ℝ)) ∈ c.openBox := Set.mem_univ_pi.2 fun x ↦ x.elim0
    have hd : (fun x : Fin 0 ↦ (0 : ℝ)) ∈ d.openBox := Set.mem_univ_pi.2 fun x ↦ x.elim0
    exact Set.disjoint_left.1 ((f : Hom 0 m n).2 a b j c d hab hfa hfb) hc hd
  · intro h
    refine ⟨(⟨fun a ↦ (φ.hom.toFun (some a)).map fun j ↦ (j, LittleCube.unit), ?_⟩ : Hom 0 m n),
      ?_⟩
    · intro a b j c d hab ha hb
      obtain ⟨i, hi, hij⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨i', hi', hij'⟩ := Option.map_eq_some_iff.1 hb
      have hi₁ : i = j := congrArg Prod.fst hij
      have hi₂ : i' = j := congrArg Prod.fst hij'
      rw [hi₁] at hi
      rw [hi₂] at hi'
      exact absurd (h a b j hi hi') hab
    · refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o ↦ ?_))
      rcases o with _ | a
      · exact φ.hom.map_point.symm
      · change Option.map Prod.fst (Option.map _ (φ.hom.toFun (some a))) = φ.hom.toFun (some a)
        rcases φ.hom.toFun (some a) with _ | j <;> rfl

end Operad.LittleCubesTensor.Sanity
