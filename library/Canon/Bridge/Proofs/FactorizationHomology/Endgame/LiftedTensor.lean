/-
Acting twice at the distinguished object, computed on a system of families.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedJoining

/-!
# Acting twice, on a system with a lifted joining

A comparison of an action with a lifted joining gives, at a family of no discs and for a path of
families from the halves of the lifted disc to that disc and its image, an isomorphism between
acting twice and acting by the product. It computes the one of the comparison with the joining.

## Main definitions

* `JoinLift.LiftedIso.tensorAt`: acting twice, on the system.

## Main results

* `JoinLift.LiftedIso.tensorIso_square`: it is the one of the descended comparison.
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
/-- Acting twice at a family of no discs, for a path from the halves of the lifted disc to that
disc and its image. -/
def tensorAt (y₀ : S.Y 0) (γ : Path (S.pre (pair 0) (L.join 0 y₀))
    (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))) (a b : A) :
    (F.obj b).obj ((F.obj a).obj (V.obj y₀ Fin.elim0)) ≅
      (F.obj (a ⊗ b)).obj (V.obj y₀ Fin.elim0) :=
  (F.obj b).mapIso (c.liftAt y₀ a Fin.elim0) ≪≫ c.liftAt (L.join 0 y₀) b _ ≪≫
    (O.relabelAt (swapFirst 0) _ (Fin.cons b (Fin.cons a Fin.elim0))).symm ≪≫
    V.cast rfl (DiscTuple.cons_swapFirst a b Fin.elim0).symm ≪≫
    (V.transport γ _).symm ≪≫ O.fuseAt (L.join 0 y₀) (Fin.cons a (Fin.cons b Fin.elim0)) ≪≫
    (c.liftAt y₀ (a ⊗ b) Fin.elim0).symm

variable {r : ℕ} {p q : ℕ} {x : S.Y p} {y : S.Y q} {X : Fin p → A} {Y : Fin q → A}
  {x' : DiscEmbeddings o p} {y' : DiscEmbeddings o q}

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [Preadditive E] in
theorem square_symm {a b a' b' : E} {f : a ≅ b} {f' : a' ≅ b'} {i : a ⟶ a'} {j : b ⟶ b'}
    (h : f.hom ≫ j = i ≫ f'.hom) : f.inv ≫ i = j ≫ f'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h]

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
omit [Preadditive E] in
/-- Two squares in a row. -/
theorem square_comp {a b c a' b' c' : E} {v : a' ⟶ b'} {v' : b' ⟶ c'} {u : a ⟶ b} {u' : b ⟶ c}
    {i : a ⟶ a'} {j : b ⟶ b'} {l : c ⟶ c'} (h : i ≫ v = u ≫ j) (h' : j ≫ v' = u' ≫ l) :
    i ≫ v ≫ v' = (u ≫ u') ≫ l := by
  rw [reassoc_of% h, h', Category.assoc]

/-- The comparison of values followed by an identification. -/
def valueIso (x : S.Y p) (X : Fin p → A) (h : φ.toMap p x = x') :
    V.obj x X ≅ σ.value.obj x' X :=
  κ.isoAt x X ≪≫ σ.value.cast h rfl

theorem valueIso_related {f : V.obj x X ≅ V.obj y Y} {f' : σ.value.obj x' X ≅ σ.value.obj y' Y}
    (h : κ.Related f f') (hx : φ.toMap p x = x') (hy : φ.toMap q y = y') :
    f.hom ≫ (valueIso σ κ y Y hy).hom = (valueIso σ κ x X hx).hom ≫ f'.hom := by
  obtain ⟨_, _, e⟩ := h
  exact e.trans (Category.assoc _ _ _).symm

theorem related_transport {x y : S.Y p} (γ : Path x y) {x' y' : DiscEmbeddings o p}
    (γ' : Path x' y') (h : ∀ t, γ' t = φ.toMap p (γ t)) (X : Fin p → A) :
    κ.Related (V.transport γ X) (σ.value.transport γ' X) := by
  obtain rfl : x' = φ.toMap p x := γ'.source.symm.trans ((h 0).trans (congrArg _ γ.source))
  obtain rfl : y' = φ.toMap p y := γ'.target.symm.trans ((h 1).trans (congrArg _ γ.target))
  obtain rfl : γ' = γ.map (φ.toMap p).continuous := Path.ext (funext h)
  exact ⟨rfl, rfl, ((congrArg (_ ≫ ·) (Category.comp_id _)).trans
    (isoAt_natural σ κ γ X)).trans (congrArg (_ ≫ ·) (Category.id_comp _).symm)⟩

variable [∀ r, (FundamentalGroupoid.map (φ.toMap r)).IsEquivalence]

theorem comparisonAt_square (z : S.Y r) {e : DiscEmbeddings o r} (he : φ.toMap r z = e)
    {e' : DiscEmbeddings o (r + 1)} (he' : φ.toMap (r + 1) (L.join r z) = e')
    (hJ : J.join r e = e') (a : A) (Z : Fin r → A) :
    (F.obj a).map (valueIso σ κ z Z he).hom ≫ ((c.toJoiningIso σ κ).comparisonAt e a Z).hom ≫
        (σ.value.cast hJ rfl).hom =
      (c.liftAt z a Z).hom ≫ (valueIso σ κ (L.join r z) (Fin.cons a Z) he').hom := by
  subst he he'
  rw [c.comparisonAt_toMap σ κ z a Z]
  simp [valueIso, imageAt, DiscValue.cast, ← Functor.map_comp_assoc]

/-- Acting twice on the system computes acting twice in the cocone. -/
theorem tensorIso_square (y₀ : S.Y 0) (γ : Path (S.pre (pair 0) (L.join 0 y₀))
      (S.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (γ' : Path ((pair 0).precomp J.disc)
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (J.join 1 J.disc)))
    (h : ∀ t, γ' t = φ.toMap 2 (γ t)) (a b : A) :
    (F.obj b).map ((F.obj a).map
        (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).hom) ≫
        ((c.toJoiningIso σ κ).tensorIso γ' a b).hom =
      (c.tensorAt y₀ γ a b).hom ≫ (F.obj (a ⊗ b)).map
        (valueIso σ κ y₀ Fin.elim0 (DiscEmbeddings.ext fun i => i.elim0)).hom := by
  have h₀ : φ.toMap 0 y₀ = DiscEmbeddings.empty o := DiscEmbeddings.ext fun i => i.elim0
  have h₁ : φ.toMap 1 (L.join 0 y₀) = J.disc :=
    (L.toMap_join y₀).trans ((congrArg (J.join 0) h₀).trans (join_zero_discs J _))
  have h₂ : φ.toMap 2 (L.join 1 (L.join 0 y₀)) = J.join 1 J.disc :=
    (L.toMap_join _).trans (congrArg (J.join 1) h₁)
  have hm : ∀ a, (F.obj a).map (valueIso σ κ y₀ Fin.elim0 h₀).hom ≫
      ((c.toJoiningIso σ κ).markedValue a).hom =
      (c.liftAt y₀ a Fin.elim0).hom ≫
        (valueIso σ κ (L.join 0 y₀) (Fin.cons a Fin.elim0) h₁).hom := fun a =>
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
  have hp : φ.toMap 2 (S.pre (pair 0) (L.join 0 y₀)) = (pair 0).precomp J.disc :=
    (φ.toMap_pre _ _).trans (congrArg _ h₁)
  have hγ := square_symm (valueIso_related σ κ
    (related_transport σ κ γ γ' h (Fin.cons a (Fin.cons b Fin.elim0))) hp hs)
  have hf := valueIso_related σ κ (κ.related_fuseAt (L.join 0 y₀)
    (Fin.cons a (Fin.cons b Fin.elim0)) h₁) hp h₁
  have hn := square_symm (i := (F.obj (a ⊗ b)).map (valueIso σ κ y₀ Fin.elim0 h₀).hom)
    (hm (a ⊗ b)).symm
  have hc' := (congrArg (_ ≫ ·) (Category.comp_id
    ((c.toJoiningIso σ κ).comparisonAt J.disc b (Fin.cons a Fin.elim0)).hom).symm).trans hc
  have hb : (F.obj b).map ((F.obj a).map (valueIso σ κ y₀ Fin.elim0 h₀).hom) ≫
      (F.obj b).map ((c.toJoiningIso σ κ).markedValue a).hom =
      (F.obj b).map (c.liftAt y₀ a Fin.elim0).hom ≫
        (F.obj b).map (valueIso σ κ (L.join 0 y₀) (Fin.cons a Fin.elim0) h₁).hom :=
    ((F.obj b).map_comp _ _).symm.trans ((congrArg (F.obj b).map (hm a)).trans
      ((F.obj b).map_comp _ _))
  exact square_comp hb (square_comp hc' (square_comp hr.symm (square_comp hk.symm
    (square_comp hγ.symm (square_comp hf.symm hn.symm)))))

end FactorizationHomology.Bridge.DiscSystem.JoinLift.LiftedIso

end
