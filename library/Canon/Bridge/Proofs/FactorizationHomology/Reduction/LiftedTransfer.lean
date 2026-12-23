/-
The product and the loop at a distinguished object, read on a system with a lifted joining.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.LiftedLoop

/-!
# The distinguished object on a system

Let an action be compared, at an object read as the distinguished object of a cocone, with the
product and a loop of a comparison with a joining.  When the comparison descends from one on a
system with a lifted joining, the object read as the value of the system at no discs has the
product and the loop of the system.

* `JoinLift.LiftedIso.tensor_at_value`, `loop_at_value`.
-/

universe w v u vE uE uS uY uE₀

open CategoryTheory MonoidalCategory Canon DiscConfiguration Topology

noncomputable section

namespace FactorizationHomology.Bridge

section Squares

variable {E : Type uE} [Category.{vE} E] {Fa Fb Fc : E ⥤ E} {Z Z' X X' V : E} {ω : X ⟶ X'}
  {e : V ≅ X'} {r : Z ⟶ Fb.obj Z'} {s : Z' ⟶ Fa.obj X}

/-- A product carried back along an isomorphism. -/
theorem product_along {q : Z ⟶ Fc.obj X} {t : Fb.obj (Fa.obj V) ⟶ Fc.obj V}
    {t' : Fb.obj (Fa.obj X') ⟶ Fc.obj X'}
    (hsq : Fb.map (Fa.map e.hom) ≫ t' = t ≫ Fc.map e.hom) {W : E} {p' : W ⟶ Z}
    {r' : W ⟶ Fb.obj Z'} (h : p' ≫ q ≫ Fc.map ω = r' ≫ Fb.map (s ≫ Fa.map ω) ≫ t') :
    p' ≫ q ≫ Fc.map (ω ≫ e.inv) = (r' ≫ Fb.map (s ≫ Fa.map (ω ≫ e.inv))) ≫ t := by
  rw [← cancel_mono (Fc.map e.hom)]
  simp only [Category.assoc, ← hsq, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id, h]
  simp only [← Functor.map_comp_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Category.comp_id]

/-- A loop carried back along an isomorphism. -/
theorem loop_along {p' : Z ⟶ Z} {t : Fb.obj (Fa.obj V) ⟶ Fb.obj (Fa.obj V)}
    {t' : Fb.obj (Fa.obj X') ⟶ Fb.obj (Fa.obj X')}
    (hsq : Fb.map (Fa.map e.hom) ≫ t' = t ≫ Fb.map (Fa.map e.hom))
    (h : p' ≫ r ≫ Fb.map (s ≫ Fa.map ω) = (r ≫ Fb.map (s ≫ Fa.map ω)) ≫ t') :
    p' ≫ r ≫ Fb.map (s ≫ Fa.map (ω ≫ e.inv)) =
      (r ≫ Fb.map (s ≫ Fa.map (ω ≫ e.inv))) ≫ t := by
  rw [← cancel_mono (Fb.map (Fa.map e.hom))]
  simp only [Category.assoc, ← hsq, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
  simp only [← Functor.map_comp_assoc, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    Category.comp_id, h]

end Squares

namespace DiscSystem.JoinLift.LiftedIso

variable {S : DiscSystem.{uY}} {M : Type uS} [TopologicalSpace M] {o : SurfaceOrientation M}
  {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {φ : Map S (disc o)} {J : DiscJoining o o} {L : JoinLift φ J} {V : Value S A E} {O : Ops V}
  {F : A ⥤ E ⥤ E} (c : L.LiftedIso O F) (σ : DiscCocone k A E o)
  (κ : Comparison O (⟨σ.relabel, σ.fuse, σ.unit⟩ : Ops (S := disc o) σ.value) φ (𝟭 E))
  [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]
  {E₀ : Type uE₀} [Category.{vE} E₀] {act : A ⥤ E₀ ⥤ E₀} {Φ₀ : E₀ ⥤ E}
  (ψ : act ⋙ (Functor.whiskeringRight E₀ E₀ E).obj Φ₀ ≅
    F ⋙ (Functor.whiskeringLeft E₀ E E).obj Φ₀)
  {X : E₀} (ω : Φ₀.obj X ≅ σ.distinguished) (y₀ : S.Y 0) (a b : A)

omit [BraidedCategory A] [BalancedBraided A] in
/-- The distinguished object, as the value of the system at no discs. -/
abbrev atValue : Φ₀.obj X ≅ V.obj y₀ Fin.elim0 :=
  ω ≪≫ (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).symm

/-- A product at the distinguished object is that of the system. -/
theorem tensor_at_value
    {μ₀ : (act.obj b).obj ((act.obj a).obj X) ⟶ (act.obj (a ⊗ b)).obj X}
    (γ : Path (S.pre (pair 0) (L.join 0 y₀))
      (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (γ' : Path ((pair 0).precomp J.disc)
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (hγ : ∀ t, γ' t = φ.toMap 2 (γ t))
    (h : Φ₀.map μ₀ ≫ (ψ.hom.app (a ⊗ b)).app X ≫ (F.obj (a ⊗ b)).map ω.hom =
      (ψ.hom.app b).app ((act.obj a).obj X) ≫
        (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map ω.hom) ≫
          ((c.toJoiningIso σ κ).tensorIso γ' a b).hom) :
    Φ₀.map μ₀ ≫ (ψ.hom.app (a ⊗ b)).app X ≫ (F.obj (a ⊗ b)).map (atValue σ κ ω y₀).hom =
      ((ψ.hom.app b).app ((act.obj a).obj X) ≫
          (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map (atValue σ κ ω y₀).hom)) ≫
        (c.tensorAt y₀ γ a b).hom := by
  exact product_along (c.tensorIso_square σ κ y₀ γ γ' hγ a b) h

/-- A loop at the acted distinguished object is that of the system. -/
theorem loop_at_value
    {l₀ : (act.obj b).obj ((act.obj a).obj X) ⟶ (act.obj b).obj ((act.obj a).obj X)}
    (δ : Path (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (δ' : Path ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc))
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (hδ : ∀ t, δ' t = φ.toMap 2 (δ t))
    (h : Φ₀.map l₀ ≫ (ψ.hom.app b).app ((act.obj a).obj X) ≫
        (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map ω.hom) =
      ((ψ.hom.app b).app ((act.obj a).obj X) ≫
          (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map ω.hom)) ≫
        ((c.toJoiningIso σ κ).doubleValue a b).hom ≫ (σ.value.transport δ' _).hom ≫
          ((c.toJoiningIso σ κ).doubleValue a b).inv) :
    Φ₀.map l₀ ≫ (ψ.hom.app b).app ((act.obj a).obj X) ≫
        (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map (atValue σ κ ω y₀).hom) =
      ((ψ.hom.app b).app ((act.obj a).obj X) ≫
          (F.obj b).map ((ψ.hom.app a).app X ≫ (F.obj a).map (atValue σ κ ω y₀).hom)) ≫
        (c.loopAt y₀ δ a b).hom := by
  exact loop_along (c.loop_square σ κ y₀ δ δ' hδ a b) h

end DiscSystem.JoinLift.LiftedIso

end FactorizationHomology.Bridge

end
