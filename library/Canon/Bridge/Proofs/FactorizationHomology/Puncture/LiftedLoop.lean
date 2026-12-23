/-
A loop of two discs at the distinguished object, computed on a system of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedTensor
import Canon.Bridge.Proofs.FactorizationHomology.Puncture.Comparison

/-!
# Loops of two discs, on a system with a lifted joining

A comparison of an action with a lifted joining carries acting twice at a family of no discs to the
lifted disc and its image.  A loop of families there gives an automorphism of acting twice, which
computes the one of the comparison with the joining along the image of the loop.

## Main definitions

* `JoinLift.LiftedIso.doubleAt`: acting twice as the lifted disc and its image.
* `JoinLift.LiftedIso.loopAt`: the automorphism of a loop.

## Main results

* `JoinLift.LiftedIso.doubleValue_square`, `JoinLift.LiftedIso.loop_square`: they are those of the
  descended comparison.
-/

universe w v u vE uE uS uY

open CategoryTheory MonoidalCategory Canon DiscConfiguration Topology

noncomputable section

namespace FactorizationHomology.Bridge.DiscSystem.JoinLift.LiftedIso

variable {S : DiscSystem.{uY}} {M : Type uS} [TopologicalSpace M] {o : SurfaceOrientation M}
  {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  {φ : Map S (disc o)} {J : DiscJoining o o} {L : JoinLift φ J} {V : Value S A E} {O : Ops V}
  {F : A ⥤ E ⥤ E} (c : L.LiftedIso O F) (σ : DiscCocone k A E o)
  (κ : Comparison O (⟨σ.relabel, σ.fuse, σ.unit⟩ : Ops (S := disc o) σ.value) φ (𝟭 E))

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [Preadditive E] in
/-- Acting twice at a family of no discs is the lifted disc and its image, exchanged. -/
def doubleAt (y₀ : S.Y 0) (a b : A) :
    (F.obj b).obj ((F.obj a).obj (V.obj y₀ Fin.elim0)) ≅
      V.obj (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
        (Fin.cons a (Fin.cons b Fin.elim0)) :=
  (F.obj b).mapIso (c.liftAt y₀ a Fin.elim0) ≪≫ c.liftAt (L.join 0 y₀) b _ ≪≫
    (O.relabelAt (swapFirst 0) _ (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
    V.cast rfl (DiscTuple.cons_swapFirst a b Fin.elim0).symm

omit [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [Preadditive E] in
/-- The automorphism of acting twice given by a loop at the lifted disc and its image. -/
def loopAt (y₀ : S.Y 0)
    (γ : Path (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))) (a b : A) :
    (F.obj b).obj ((F.obj a).obj (V.obj y₀ Fin.elim0)) ≅
      (F.obj b).obj ((F.obj a).obj (V.obj y₀ Fin.elim0)) :=
  c.doubleAt y₀ a b ≪≫ V.transport γ _ ≪≫ (c.doubleAt y₀ a b).symm

variable [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]

omit [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence] in
/-- The family of the lifted disc and its image lies over that of the disc and its image. -/
theorem toMap_twice (L : JoinLift φ J) (y₀ : S.Y 0) :
    φ.toMap 2 (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))) =
      (DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc) :=
  (φ.toMap_pre _ _).trans (congrArg _ ((L.toMap_join _).trans (congrArg (J.join 1)
    ((L.toMap_join y₀).trans (join_zero_discs J _)))))

/-- Acting twice on the system computes acting twice in the cocone. -/
theorem doubleValue_square (y₀ : S.Y 0) (a b : A) :
    (F.obj b).map ((F.obj a).map
        (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).hom) ≫
        ((c.toJoiningIso σ κ).doubleValue a b).hom =
      (c.doubleAt y₀ a b).hom ≫
        (valueIso σ κ _ (Fin.cons a (Fin.cons b Fin.elim0)) (toMap_twice L y₀)).hom := by
  have h₀ : φ.toMap 0 y₀ = DiscEmbeddings.empty o := DiscEmbeddings.ext fun i => i.elim0
  have h₁ : φ.toMap 1 (L.join 0 y₀) = J.disc :=
    (L.toMap_join y₀).trans ((congrArg (J.join 0) h₀).trans (join_zero_discs J _))
  have h₂ : φ.toMap 2 (L.join 1 (L.join 0 y₀)) = J.join 1 J.disc :=
    (L.toMap_join _).trans (congrArg (J.join 1) h₁)
  have hm : (F.obj a).map (valueIso σ κ y₀ Fin.elim0 h₀).hom ≫
      ((c.toJoiningIso σ κ).markedValue a).hom =
      (c.liftAt y₀ a Fin.elim0).hom ≫
        (valueIso σ κ (L.join 0 y₀) (Fin.cons a Fin.elim0) h₁).hom :=
    c.comparisonAt_square σ κ y₀ h₀ h₁ (join_zero_discs J _) a Fin.elim0
  have hc := c.comparisonAt_square σ κ (L.join 0 y₀) h₁ h₂ rfl b (Fin.cons a Fin.elim0)
  have hs : φ.toMap 2 (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))) =
      (DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc) :=
    (φ.toMap_pre _ _).trans (congrArg _ h₂)
  have hr := square_symm (valueIso_related σ κ
    (κ.related_relabelAt (swapFirst 0) (L.join 1 (L.join 0 y₀))
      (Fin.cons b (Fin.cons a Fin.elim0)) h₂) hs h₂)
  have hk := valueIso_related σ κ (κ.related_cast
    (rfl : S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)) = _)
    (DiscTuple.cons_swapFirst a b Fin.elim0).symm rfl hs) hs hs
  have hc' := (congrArg (_ ≫ ·) (Category.comp_id
    ((c.toJoiningIso σ κ).comparisonAt J.disc b (Fin.cons a Fin.elim0)).hom).symm).trans hc
  have hb : (F.obj b).map ((F.obj a).map (valueIso σ κ y₀ Fin.elim0 h₀).hom) ≫
      (F.obj b).map ((c.toJoiningIso σ κ).markedValue a).hom =
      (F.obj b).map (c.liftAt y₀ a Fin.elim0).hom ≫
        (F.obj b).map (valueIso σ κ (L.join 0 y₀) (Fin.cons a Fin.elim0) h₁).hom :=
    ((F.obj b).map_comp _ _).symm.trans ((congrArg (F.obj b).map hm).trans
      ((F.obj b).map_comp _ _))
  exact square_comp hb (square_comp hc' (square_comp hr.symm hk.symm))

/-- The automorphism of a loop on the system computes the one of its image in the cocone. -/
theorem loop_square (y₀ : S.Y 0)
    (γ : Path (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (γ' : Path ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc))
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (h : ∀ t, γ' t = φ.toMap 2 (γ t)) (a b : A) :
    (F.obj b).map ((F.obj a).map
        (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).hom) ≫
      ((c.toJoiningIso σ κ).doubleValue a b).hom ≫ (σ.value.transport γ' _).hom ≫
        ((c.toJoiningIso σ κ).doubleValue a b).inv =
      (c.loopAt y₀ γ a b).hom ≫ (F.obj b).map ((F.obj a).map
        (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).hom) := by
  have hs := toMap_twice L y₀
  exact square_comp (c.doubleValue_square σ κ y₀ a b) (square_comp
    (valueIso_related σ κ (related_transport σ κ γ γ' h (Fin.cons a (Fin.cons b Fin.elim0)))
      hs hs).symm
    (square_symm (f' := (c.toJoiningIso σ κ).doubleValue a b)
      (c.doubleValue_square σ κ y₀ a b).symm).symm)

end FactorizationHomology.Bridge.DiscSystem.JoinLift.LiftedIso

end
