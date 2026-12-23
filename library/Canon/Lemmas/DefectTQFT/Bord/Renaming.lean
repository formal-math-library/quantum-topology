/-
Morphisms of renamed decorated bordisms.
-/
import Canon.DefectTQFT.Bord.Category

/-!
# Bordisms on renamed complexes

* `DefectTQFT.DefectBordism.toHom_eq_of_isoRelEnds`: isomorphic bordisms give one morphism.
* `DefectTQFT.DefectBordism.toHom_comp_renameHom`: reading the outgoing end through a renaming.
* `DefectTQFT.DefectBordism.renameHom_comp_toHom_eq`: a union of renamings of two bordisms without
  common vertices represents their product, read through the renamings of the ends.
-/

noncomputable section

open CategoryTheory

universe u

namespace DefectTQFT

open StratifiedComplex Prebordism DefectObj

variable {n : ℕ} {D : DefectData.{u} n} {M N M' N' A B : DefectObj D}

namespace DefectBordism

/-- Isomorphic bordisms give one morphism. -/
theorem toHom_eq_of_isoRelEnds {W V : DefectBordism M N}
    (h : W.toPrebordism.IsoRelEnds V.toPrebordism) : W.toHom = V.toHom :=
  toHom_eq_toHom_iff.2 (CollarEquiv.of_iso W.hasEnds V.hasEnds h)

/-- A bordism with the complex and the incoming end of another, and with the outgoing end read
through a renaming, is that one followed by the renaming. -/
theorem toHom_comp_renameHom {W : DefectBordism M N} {W' : DefectBordism M N'} {f : ℕ → ℕ}
    (hf : Set.InjOn f N.complex.vertices) (hN : N'.complex = N.complex.map f)
    (hc : W'.complex = W.complex) (hi : ∀ v ∈ M.complex.vertices, W'.inMap v = W.inMap v)
    (ho : ∀ v ∈ N.complex.vertices, W'.outMap (f v) = W.outMap v) :
    W.toHom ≫ renameHom f hf hN = W'.toHom := by
  refine Quotient.sound ((comp_renumber_collarEquiv W.hasEnds hf hN).trans
    (CollarEquiv.of_iso (W.hasEnds.twistOut hf hN) W'.hasEnds
      (isoRelEnds_of_eqOn (W.hasEnds.twistOut hf hN) hc hi fun w hw => ?_)))
  obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hf hN hw
  show W'.outMap (f v) = W.outMap (Function.invFunOn f N.complex.vertices (f v))
  rw [hf.leftInvOn_invFunOn hv]
  exact ho v hv

/-- A union of renamings of two bordisms without common vertices represents their product, read
through renamings of the two ends. -/
theorem renameHom_comp_toHom_eq {W : DefectBordism M N} {W' : DefectBordism M' N'}
    {U : DefectBordism A B} {α β : ℕ → ℕ} (hα : Set.InjOn α (M.tensor M').complex.vertices)
    (hA : A.complex = (M.tensor M').complex.map α)
    (hβ : Set.InjOn β (N.tensor N').complex.vertices)
    (hB : B.complex = (N.tensor N').complex.map β) {r r' : ℕ → ℕ}
    (hr : Set.InjOn r W.complex.vertices) (hr' : Set.InjOn r' W'.complex.vertices)
    (hdisj : Disjoint (r '' W.complex.vertices) (r' '' W'.complex.vertices))
    (hc : U.complex = (W.complex.map r).union (W'.complex.map r'))
    (hi : ∀ v ∈ M.complex.vertices, U.inMap (α (2 * v)) = r (W.inMap v))
    (hi' : ∀ v ∈ M'.complex.vertices, U.inMap (α (2 * v + 1)) = r' (W'.inMap v))
    (ho : ∀ v ∈ N.complex.vertices, U.outMap (β (2 * v)) = r (W.outMap v))
    (ho' : ∀ v ∈ N'.complex.vertices, U.outMap (β (2 * v + 1)) = r' (W'.outMap v)) :
    renameHom α hα hA ≫ U.toHom = tensorMor W.toHom W'.toHom ≫ renameHom β hβ hB := by
  have hT := W.hasEnds.tensor W'.hasEnds
  have hUin := U.hasEnds.twistIn hα hA
  have hTout := hT.twistOut hβ hB
  refine Quotient.sound ((renumber_comp_collarEquiv U.hasEnds hα hA).trans
    (.trans ?_ (comp_renumber_collarEquiv hT hβ hB).symm))
  let c : ℕ → ℕ := fun x => if x % 2 = 0 then r (x / 2) else r' (x / 2)
  have hc₁ : c ∘ (2 * ·) = r := funext fun x => by simp [c]
  have hc₂ : c ∘ (2 * · + 1) = r' := funext fun x => by
    simp [c, show (2 * x + 1) / 2 = x by omega]
  have hinj : Set.InjOn c ((W.complex.map (2 * ·)).vertices ∪
      (W'.complex.map (2 * · + 1)).vertices) := by
    rw [vertices_map (injOn_two_mul _), vertices_map (injOn_two_mul_add_one _)]
    have e₁ : ∀ x, c (2 * x) = r x := congrFun hc₁
    have e₂ : ∀ x, c (2 * x + 1) = r' x := congrFun hc₂
    rintro p (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) q (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) h <;>
      simp only [e₁, e₂] at h
    · rw [hr hx hy h]
    · exact absurd h (hdisj.ne_of_mem (Set.mem_image_of_mem r hx) (Set.mem_image_of_mem r' hy))
    · exact absurd h.symm
        (hdisj.ne_of_mem (Set.mem_image_of_mem r hy) (Set.mem_image_of_mem r' hx))
    · rw [hr' hx hy h]
  refine (CollarEquiv.of_iso hTout hUin (isoRelEnds_of_map hTout (r := c)
    (vertices_union ▸ hinj) ?_ (fun v hv => ?_) fun w hw => ?_)).symm
  · show U.complex = ((W.complex.map (2 * ·)).union (W'.complex.map (2 * · + 1))).map c
    rw [map_two_union hinj, hc₁, hc₂, hc]
  · show U.inMap (α v) = c (if v % 2 = 0 then 2 * W.inMap (v / 2) else 2 * W'.inMap (v / 2) + 1)
    rcases mem_vertices_tensor M M' v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [if_pos (by omega), Nat.mul_div_cancel_left a two_pos, hi a ha]
      exact (congrFun hc₁ _).symm
    · rw [if_neg (by omega), show (2 * a + 1) / 2 = a by omega, hi' a ha]
      exact (congrFun hc₂ _).symm
  · obtain ⟨v, hv, rfl⟩ := exists_eq_of_mem_vertices hβ hB hw
    show U.outMap (β v) = c ((fun v => if v % 2 = 0 then 2 * W.outMap (v / 2)
      else 2 * W'.outMap (v / 2) + 1) (Function.invFunOn β (N.tensor N').complex.vertices (β v)))
    rw [hβ.leftInvOn_invFunOn hv]
    rcases mem_vertices_tensor N N' v hv with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
    · simp only [Nat.mul_mod_right, if_true, Nat.mul_div_cancel_left a two_pos, ho a ha]
      exact (congrFun hc₁ _).symm
    · simp only [show (2 * a + 1) % 2 = 1 by omega, one_ne_zero, if_false,
        show (2 * a + 1) / 2 = a by omega, ho' a ha]
      exact (congrFun hc₂ _).symm

end DefectBordism

end DefectTQFT

end
