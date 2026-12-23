/-
Endofunctors passing through a transform in the object and in the kernel.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.TransformShiftNatural

/-!
# Endofunctors passing through a transform in its two variables

The transform of a kernel `K` by a bifunctor `B`, a functor `P` before it and `Φ` after it is
`X ↦ Φ (B (P X) K)`.  An endofunctor of the kernels that passes through the second variable of `B`
and through `Φ` comes out of the transform, naturally in both variables.  It commutes with an
endofunctor of the objects as soon as the exchanges of the two variables of `B`, and those of `Φ`,
commute.

## Main definitions and results

* `CategoryTheory.Functor.transformKernelIso`
* `CategoryTheory.Functor.transformKernelIso_exchange`
-/

noncomputable section

namespace CategoryTheory.Functor

variable {A C C' D E : Type*} [Category* A] [Category* C] [Category* C'] [Category* D] [Category* E]
  (B : C ⥤ C' ⥤ D) {P : A ⥤ C} {Φ : D ⥤ E}

section

variable {U₂ : C' ⥤ C'} {U₃ : D ⥤ D} {U₄ : E ⥤ E}

/-- An endofunctor of the kernels that passes through the second variable of `B` and through `Φ`
comes out of the transform. -/
def transformKernelIso
    (r : B ⋙ (whiskeringLeft _ _ _).obj U₂ ≅ B ⋙ (whiskeringRight _ _ _).obj U₃)
    (q' : U₃ ⋙ Φ ≅ Φ ⋙ U₄) :
    U₂ ⋙ B.flip ⋙ (whiskeringLeft _ _ _).obj P ⋙ (whiskeringRight _ _ _).obj Φ ≅
      (B.flip ⋙ (whiskeringLeft _ _ _).obj P ⋙ (whiskeringRight _ _ _).obj Φ) ⋙
        (whiskeringRight _ _ _).obj U₄ :=
  NatIso.ofComponents
    (fun K => NatIso.ofComponents
      (fun X => Φ.mapIso ((r.app (P.obj X)).app K) ≪≫ q'.app ((B.obj (P.obj X)).obj K))
      fun {X Y} f => by
        have h₁ := NatTrans.congr_app (r.hom.naturality (P.map f)) K
        have h₂ := q'.hom.naturality ((B.map (P.map f)).app K)
        dsimp at h₁ h₂ ⊢
        simp only [← Φ.map_comp_assoc]
        rw [h₁, Φ.map_comp, Category.assoc, Category.assoc, h₂])
    fun {K L} g => by
      ext X
      have h₁ := (r.hom.app (P.obj X)).naturality g
      have h₂ := q'.hom.naturality ((B.obj (P.obj X)).map g)
      dsimp at h₁ h₂ ⊢
      simp only [← Φ.map_comp_assoc]
      rw [h₁, Φ.map_comp, Category.assoc, Category.assoc, h₂]

theorem transformKernelIso_hom_app_app
    (r : B ⋙ (whiskeringLeft _ _ _).obj U₂ ≅ B ⋙ (whiskeringRight _ _ _).obj U₃)
    (q' : U₃ ⋙ Φ ≅ Φ ⋙ U₄) (K : C') (X : A) :
    ((transformKernelIso B (P := P) r q').hom.app K).app X =
      Φ.map ((r.hom.app (P.obj X)).app K) ≫ q'.hom.app ((B.obj (P.obj X)).obj K) :=
  rfl

end

section

variable (B : C ⥤ C ⥤ D) {S₁ : A ⥤ A} {S₂ U₂ : C ⥤ C} {S₃ U₃ : D ⥤ D} {S₄ U₄ : E ⥤ E}
  (p : S₁ ⋙ P ≅ P ⋙ S₂) (t : S₂ ⋙ B ≅ B ⋙ (whiskeringRight _ _ _).obj S₃)
  (q : S₃ ⋙ Φ ≅ Φ ⋙ S₄)
  (r : B ⋙ (whiskeringLeft _ _ _).obj U₂ ≅ B ⋙ (whiskeringRight _ _ _).obj U₃)
  (q' : U₃ ⋙ Φ ≅ Φ ⋙ U₄) (c₃ : U₃ ⋙ S₃ ⟶ S₃ ⋙ U₃) (c₄ : U₄ ⋙ S₄ ⟶ S₄ ⋙ U₄)

/-- **Exchanges in the object and in the kernel commute**, when they do in `B` and in `Φ`. -/
theorem transformKernelIso_exchange
    (hB : ∀ Y K, (t.hom.app Y).app (U₂.obj K) ≫ S₃.map ((r.hom.app Y).app K) ≫
      c₃.app ((B.obj Y).obj K) =
        (r.hom.app (S₂.obj Y)).app K ≫ U₃.map ((t.hom.app Y).app K))
    (hΦ : ∀ Z, q.hom.app (U₃.obj Z) ≫ S₄.map (q'.hom.app Z) ≫ c₄.app (Φ.obj Z) =
      Φ.map (c₃.app Z) ≫ q'.hom.app (S₃.obj Z) ≫ U₄.map (q.hom.app Z))
    (K : C) (X : A) :
    ((transformCommIso B p t q).hom.app (U₂.obj K)).app X ≫
        S₄.map (((transformKernelIso B (P := P) r q').hom.app K).app X) ≫
          c₄.app (Φ.obj ((B.obj (P.obj X)).obj K)) =
      ((transformKernelIso B (P := P) r q').hom.app K).app (S₁.obj X) ≫
        U₄.map (((transformCommIso B p t q).hom.app K).app X) := by
  have hp := NatTrans.congr_app (r.hom.naturality (p.hom.app X)) K
  have hq := q.hom.naturality ((r.hom.app (P.obj X)).app K)
  have hu := q'.hom.naturality ((t.hom.app (P.obj X)).app K)
  have hv := q'.hom.naturality ((B.map (p.hom.app X)).app K)
  have hb := hB (P.obj X) K
  have hf := hΦ ((B.obj (P.obj X)).obj K)
  dsimp [transformCommIso, transformKernelIso] at hp hq hu hv hb hf ⊢
  simp only [Functor.map_comp, Category.assoc] at hp hq hu hv hb hf ⊢
  rw [← reassoc_of% hq, hf, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc, ← Φ.map_comp_assoc,
    Category.assoc, Category.assoc, hb, reassoc_of% hp]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hu, reassoc_of% hv]

end

end CategoryTheory.Functor

end
