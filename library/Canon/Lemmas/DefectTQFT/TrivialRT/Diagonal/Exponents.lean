import Canon.Lemmas.DefectTQFT.TrivialRT.Diagonal.Expansion

/-!
# The exponents of the insertions at colours

At colours that agree across the edges inside the surfaces, and where every triangle has one edge
along a line, the insertions at triangles, edges and ends leave one for each vertex inside a
surface, to the weight of the vertex.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main results

* `DefectTQFT.Diagonal.prod_exponents`.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.Diagonal

open GraphChoices

variable {k : Type u} [Field k] {n : ℕ} {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {S : Fin n → C} {ψ : Fin n → kˣ} {φ : kˣ}
  {K : StratifiedComplex (trivialRTLabel k) 0} {c : GraphChoices K}
  {M N : StratifiedComplex (trivialRTLabel k) 1} {fi fo : ℕ → ℕ}

/-- **The insertions at colours leave one for each vertex inside a surface.** -/
theorem prod_exponents (h : IsDiagonal S ψ φ K c M N fi fo) [Fintype (SurfaceCell K)]
    [Fintype (InteriorPair K)] [Fintype (EndFlag K fi M)] [Fintype (EndFlag K fo N)]
    [Fintype (SurfaceVertex K)] (κ : SurfaceCell K → Fin n)
    (hκ : ∀ q : InteriorPair K, κ q.1.1 = κ q.1.2.1)
    (hw : ∀ q : InteriorPair K, simplexWeight M N fi fo q.1.2.2 = 2)
    (hone : ∀ t : SurfaceCell K, ∃! f : Flag K, f.1 = t ∧ ∃ e : LineCell K, f.2.1 = e.cell) :
    (∏ t, ψ (κ t) ^ c.triangleExponent M N fi fo t) *
        (∏ q : InteriorPair K, ψ (κ q.1.1) ^ (-simplexWeight M N fi fo q.1.2.2)) *
        ((∏ q : EndFlag K fi M, ψ (κ q.1.2) ^ (-1 : ℤ)) *
          ∏ q : EndFlag K fo N, ψ (κ q.1.2) ^ (-1 : ℤ)) =
      ∏ z : SurfaceVertex K, ψ (κ (c.anchor z)) ^ simplexWeight M N fi fo {z.1.1} := by
  classical
  have := Fintype.ofFinite (Flag K)
  have := Fintype.ofFinite {f : Flag K // ∃ e : LineCell K, f.2.1 = e.cell}
  -- every flag by its owner
  let g : (InteriorPair K ⊕ InteriorPair K) ⊕ {f : Flag K // ∃ e : LineCell K, f.2.1 = e.cell} ⊕
      EndFlag K fi M ⊕ EndFlag K fo N → Flag K :=
    Sum.elim
      (Sum.elim (fun q => ⟨q.1.1, q.1.2.2, q.2.2.1, q.2.1⟩)
        fun q => ⟨q.1.2.1, q.1.2.2, q.2.2.2.1, q.2.1⟩)
      (Sum.elim Subtype.val (Sum.elim
        (fun q => ⟨q.1.2, q.1.1.cell.image fi, q.2, h.card_in q.1.1⟩)
        fun q => ⟨q.1.2, q.1.1.cell.image fo, q.2, h.card_out q.1.1⟩))
  have hne : ∀ q : InteriorPair K, q.1.1 ≠ q.1.2.1 := fun q e =>
    lt_irrefl _ (e ▸ q.2.2.2.2.2)
  let own : (InteriorPair K ⊕ InteriorPair K) ⊕ {f : Flag K // ∃ e : LineCell K, f.2.1 = e.cell} ⊕
      EndFlag K fi M ⊕ EndFlag K fo N →
        InteriorPair K ⊕ LineCell K ⊕ EndFlag K fi M ⊕ EndFlag K fo N :=
    Sum.elim (Sum.elim .inl .inl)
      (Sum.elim (fun f => .inr (.inl f.2.choose)) fun q => .inr (.inr q))
  have hown : ∀ a b, g a = g b → own a = own b := by
    intro a b hab
    have hspec : ∀ a, Sum.elim (fun q => (g a).2.1 = q.1.2.2 ∧
        ((g a).1 = q.1.1 ∨ (g a).1 = q.1.2.1)) (Sum.elim (fun e => (g a).2.1 = e.cell)
          (Sum.elim (fun q => (g a).1 = q.1.2 ∧ (g a).2.1 = q.1.1.cell.image fi)
            fun q => (g a).1 = q.1.2 ∧ (g a).2.1 = q.1.1.cell.image fo)) (own a) := by
      rintro ((q | q) | f | q | q)
      exacts [⟨rfl, .inl rfl⟩, ⟨rfl, .inr rfl⟩, f.2.choose_spec, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩]
    exact (h.existsUnique_owner (g a)).unique (hspec a) (hab ▸ hspec b)
  have hg : Function.Bijective g := by
    refine ⟨fun a b hab => ?_, fun f => ?_⟩
    · have ho := hown a b hab
      rcases a with (q | q) | f | q | q <;> rcases b with (q' | q') | f' | q' | q' <;>
        simp only [own, g, Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, Sum.inr.injEq,
          reduceCtorEq] at ho hab
      all_goals first
        | (subst ho; rfl)
        | (obtain rfl := Subtype.ext hab; rfl)
        | (subst ho; exact absurd (congrArg Sigma.fst hab) (hne q))
        | (subst ho; exact absurd (congrArg Sigma.fst hab).symm (hne q))
    · obtain ⟨o, ho, -⟩ := h.existsUnique_owner f
      rcases o with q | e | q | q
      · obtain ⟨h₂, h₁ | h₁⟩ := ho
        exacts [⟨.inl (.inl q), (Sigma.subtype_ext h₁ h₂).symm⟩,
          ⟨.inl (.inr q), (Sigma.subtype_ext h₁ h₂).symm⟩]
      · exact ⟨.inr (.inl ⟨f, e, ho⟩), rfl⟩
      · exact ⟨.inr (.inr (.inl q)), (Sigma.subtype_ext ho.1 ho.2).symm⟩
      · exact ⟨.inr (.inr (.inr q)), (Sigma.subtype_ext ho.1 ho.2).symm⟩
  have hline : ∏ f : {f : Flag K // ∃ e : LineCell K, f.2.1 = e.cell}, ψ (κ f.1.1) =
      ∏ t, ψ (κ t) := by
    refine Fintype.prod_bijective (fun f => f.1.1) ⟨fun a b hab => Subtype.ext ?_, fun t => ?_⟩
      _ _ fun f => rfl
    · exact (hone a.1.1).unique ⟨rfl, a.2⟩ ⟨hab.symm, b.2⟩
    · obtain ⟨f, ⟨rfl, hf⟩, -⟩ := hone t
      exact ⟨⟨f, hf⟩, rfl⟩
  have hflags : ∏ f : Flag K, ψ (κ f.1) = ∏ t, ψ (κ t) ^ 3 := by
    rw [← prod_fiberwise univ (fun f : Flag K => f.1) fun f => ψ (κ f.1)]
    refine prod_congr rfl fun t _ => ?_
    rw [prod_congr rfl (g := fun _ => ψ (κ t)) fun f hf => by rw [(mem_filter.1 hf).2],
      prod_const]
    refine Units.ext ?_
    have h₃ := prod_flags (K := K) t fun _ => (ψ (κ t) : k)
    rw [prod_const, prod_const, card_univ, Fintype.card_fin] at h₃
    push_cast
    exact h₃
  -- the products
  have hsplit : (∏ q : InteriorPair K, ψ (κ q.1.1) ^ 2) *
      ((∏ q : EndFlag K fi M, ψ (κ q.1.2)) * ∏ q : EndFlag K fo N, ψ (κ q.1.2)) =
      ∏ t, ψ (κ t) ^ 2 := by
    rw [← mul_right_inj (∏ f : {f : Flag K // ∃ e : LineCell K, f.2.1 = e.cell}, ψ (κ f.1.1))]
    conv_rhs => rw [hline, ← prod_mul_distrib, prod_congr rfl fun t _ => (pow_succ' _ 2).symm,
      ← hflags, ← (Equiv.ofBijective g hg).prod_comp]
    simp only [Fintype.prod_sum_type, Equiv.ofBijective_apply, g, Sum.elim_inl, Sum.elim_inr]
    rw [← prod_mul_distrib (f := fun q : InteriorPair K => ψ (κ q.1.1)),
      prod_congr rfl fun q _ => (congrArg (ψ (κ q.1.1) * ψ ·) (hκ q).symm).trans (sq _).symm]
    ac_rfl
  have hvertex : (∏ t, ψ (κ t) ^ c.triangleExponent M N fi fo t) =
      (∏ t, ψ (κ t) ^ 2) *
        ∏ z : SurfaceVertex K, ψ (κ (c.anchor z)) ^ simplexWeight M N fi fo {z.1.1} := by
    simp only [triangleExponent, finsum_eq_sum_of_fintype, zpow_add, zpow_two, ← sq,
      prod_mul_distrib]
    refine congrArg _ ?_
    rw [← prod_fiberwise univ c.anchor fun z => ψ (κ (c.anchor z)) ^
      simplexWeight M N fi fo {z.1.1}]
    refine prod_congr rfl fun t _ => ?_
    rw [← sum_filter]
    refine (?_ : _ = ∏ z with c.anchor z = t, ψ (κ t) ^ simplexWeight M N fi fo {z.1.1}).trans
      (prod_congr rfl fun z hz => by rw [(mem_filter.1 hz).2])
    induction univ.filter (fun z => c.anchor z = t) using Finset.induction_on with
    | empty => simp
    | insert z s hz ih => rw [sum_insert hz, prod_insert hz, zpow_add, ih]
  have hneg : ((∏ q : InteriorPair K, ψ (κ q.1.1) ^ (-simplexWeight M N fi fo q.1.2.2)) *
      ((∏ q : EndFlag K fi M, ψ (κ q.1.2) ^ (-1 : ℤ)) *
        ∏ q : EndFlag K fo N, ψ (κ q.1.2) ^ (-1 : ℤ))) = (∏ t, ψ (κ t) ^ 2)⁻¹ := by
    rw [← hsplit, mul_inv, mul_inv]
    simp only [hw, zpow_neg, zpow_one, prod_inv_distrib, zpow_two, sq]
  rw [mul_assoc, hneg, hvertex, mul_comm (∏ t, ψ (κ t) ^ 2), mul_inv_cancel_right]

end DefectTQFT.Diagonal
