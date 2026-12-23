/-
Two actions at a marked interval agree through a comparison of cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.Universal

/-!
# Actions at a marked interval, compared through an isomorphism of cocones

Let `τ` and `σ` be cocones on a surface with a marked interval, each with an action that puts the
marked disc next to a family pushed away, and `Φ` a functor carrying `τ` to `σ`.  Acting and then
applying `Φ`, and applying `Φ` and then acting, make isomorphic cocones out of `τ`; so when `τ` is
a factorization homology the two functors are isomorphic, compatibly with the marked discs.

* `FactorizationHomology.Bridge.shiftHom`: the isomorphism of the two cocones.
* `FactorizationHomology.Bridge.exists_commutation`: the isomorphism of the two functors.
-/

universe w v u uD uS

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace FactorizationHomology.Bridge

open Canon (BalancedBraided DiscValue DiscEmbeddings DiscConfiguration SurfaceOrientation
  MarkedInterval PresentableLinearCategory IsCocontinuousBilinear)

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {S : Type uS} [TopologicalSpace S] {o : SurfaceOrientation S} {I : MarkedInterval o}
  {D D' : PresentableLinearCategory.{w, v, uD} k}
  {σ : Canon.DiscCocone k A D.carrier o} {τ : Canon.DiscCocone k A D'.carrier o}
  {act : A ⥤ D.carrier ⥤ D.carrier} {act' : A ⥤ D'.carrier ⥤ D'.carrier}
  (T : MarkedInterval.JoinCoconeIso I σ act) (T' : MarkedInterval.JoinCoconeIso I τ act')
  (Φ : D' ⟶ D) (f : ((τ.postcompFunctor D).obj Φ).Hom σ)

/-- The isomorphism of cocones at one family of discs. -/
def carryAt {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    Φ.functor.obj (τ.value.obj e X) ≅ σ.value.obj e X :=
  homAt f e X

/-- At one family of discs: acting and then the functor is the functor and then acting. -/
def shiftAt (a : A) {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A) :
    Φ.functor.obj ((act'.obj a).obj (τ.value.obj e X)) ≅
      (act.obj a).obj (Φ.functor.obj (τ.value.obj e X)) :=
  Φ.functor.mapIso (T'.comparisonAt e a X) ≪≫ carryAt Φ f (I.join r e) (Fin.cons a X) ≪≫
    (T.comparisonAt e a X).symm ≪≫ (act.obj a).mapIso (carryAt Φ f e X).symm

/-- Two squares across the comparison, one after the other. -/
theorem carry_comp {r₀ r₁ r₂ : ℕ} {e₀ : DiscEmbeddings o r₀} {e₁ : DiscEmbeddings o r₁}
    {e₂ : DiscEmbeddings o r₂} {X₀ : Fin r₀ → A} {X₁ : Fin r₁ → A} {X₂ : Fin r₂ → A}
    {M' : τ.value.obj e₀ X₀ ≅ τ.value.obj e₁ X₁} {N' : τ.value.obj e₁ X₁ ≅ τ.value.obj e₂ X₂}
    {M : σ.value.obj e₀ X₀ ≅ σ.value.obj e₁ X₁} {N : σ.value.obj e₁ X₁ ≅ σ.value.obj e₂ X₂}
    (hM : Φ.functor.map M'.hom ≫ (carryAt Φ f e₁ X₁).hom = (carryAt Φ f e₀ X₀).hom ≫ M.hom)
    (hN : Φ.functor.map N'.hom ≫ (carryAt Φ f e₂ X₂).hom = (carryAt Φ f e₁ X₁).hom ≫ N.hom) :
    Φ.functor.map (M' ≪≫ N').hom ≫ (carryAt Φ f e₂ X₂).hom =
      (carryAt Φ f e₀ X₀).hom ≫ (M ≪≫ N).hom := by
  simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
  rw [hN, reassoc_of% hM]

theorem carry_cast {r : ℕ} {e e' : DiscEmbeddings o r} (he : e = e') {X X' : Fin r → A}
    (hX : X = X') :
    Φ.functor.map (τ.value.cast he hX).hom ≫ (carryAt Φ f e' X').hom =
      (carryAt Φ f e X).hom ≫ (σ.value.cast he hX).hom := by
  refine Eq.trans ?_ (homAt_cast f he hX)
  exact congrArg (· ≫ _) (congrArg Iso.hom
    (Canon.DiscCocone.postcompValue_cast Φ.functor τ.value he hX)).symm

omit [CommRing k] [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- Four squares in a row. -/
theorem four_squares {E E' : Type*} [Category E] [Category E'] (F : E' ⥤ E) (G' : E' ⥤ E')
    (G : E ⥤ E) {x x' y y' : E'} {u u' v v' : E} {cx : G'.obj x ≅ y} {cx' : G'.obj x' ≅ y'}
    {du : G.obj u ≅ v} {du' : G.obj u' ≅ v'} {fx : F.obj x ≅ u} {fx' : F.obj x' ≅ u'}
    {fy : F.obj y ≅ v} {fy' : F.obj y' ≅ v'} {p : x ⟶ x'} {q : u ⟶ u'} {M' : y ⟶ y'} {M : v ⟶ v'}
    (h₁ : G'.map p ≫ cx'.hom = cx.hom ≫ M') (h₂ : G.map q ≫ du'.hom = du.hom ≫ M)
    (hp : F.map p ≫ fx'.hom = fx.hom ≫ q) (hM : F.map M' ≫ fy'.hom = fy.hom ≫ M) :
    F.map (G'.map p) ≫ (F.mapIso cx' ≪≫ fy' ≪≫ du'.symm ≪≫ G.mapIso fx'.symm).hom =
      (F.mapIso cx ≪≫ fy ≪≫ du.symm ≪≫ G.mapIso fx.symm).hom ≫ G.map (F.map p) := by
  have hq : fx.inv ≫ F.map p = q ≫ fx'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hp]
  have hM' : du.inv ≫ G.map q = M ≫ du'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h₂]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp_assoc, ← Functor.map_comp, hq,
    Functor.map_comp, reassoc_of% hM', reassoc_of% hM]

theorem shift_square {a : A} {r r' : ℕ} {e : DiscEmbeddings o r} {e' : DiscEmbeddings o r'}
    {X : Fin r → A} {X' : Fin r' → A} {p : τ.value.obj e X ⟶ τ.value.obj e' X'}
    {q : σ.value.obj e X ⟶ σ.value.obj e' X'}
    {M' : τ.value.obj (I.join r e) (Fin.cons a X) ⟶ τ.value.obj (I.join r' e') (Fin.cons a X')}
    {M : σ.value.obj (I.join r e) (Fin.cons a X) ⟶ σ.value.obj (I.join r' e') (Fin.cons a X')}
    (h₁ : (act'.obj a).map p ≫ (T'.comparisonAt e' a X').hom =
      (T'.comparisonAt e a X).hom ≫ M')
    (h₂ : (act.obj a).map q ≫ (T.comparisonAt e' a X').hom = (T.comparisonAt e a X).hom ≫ M)
    (hp : Φ.functor.map p ≫ (carryAt Φ f e' X').hom = (carryAt Φ f e X).hom ≫ q)
    (hM : Φ.functor.map M' ≫ (carryAt Φ f (I.join r' e') (Fin.cons a X')).hom =
      (carryAt Φ f (I.join r e) (Fin.cons a X)).hom ≫ M) :
    Φ.functor.map ((act'.obj a).map p) ≫ (shiftAt T T' Φ f a e' X').hom =
      (shiftAt T T' Φ f a e X).hom ≫ (act.obj a).map (Φ.functor.map p) :=
  four_squares Φ.functor (act'.obj a) (act.obj a) h₁ h₂ hp hM

/-- Acting and then the functor, and the functor and then acting, make isomorphic cocones. -/
def shiftHom (hc : IsCocontinuousBilinear k act) (hc' : IsCocontinuousBilinear k act') (a : A) :
    haveI := (hc.cocontinuousLinear_left a).additive
    haveI := (hc.cocontinuousLinear_left a).linear
    haveI := (hc.cocontinuousLinear_left a).preservesColimits
    haveI := (hc'.cocontinuousLinear_left a).additive
    haveI := (hc'.cocontinuousLinear_left a).linear
    haveI := (hc'.cocontinuousLinear_left a).preservesColimits
    haveI := Φ.linear
    haveI := Φ.preservesColimits
    (τ.postcomp (act'.obj a ⋙ Φ.functor)).Hom (τ.postcomp (Φ.functor ⋙ act.obj a)) where
  iso r := NatIso.ofComponents
    (fun e => NatIso.ofComponents (fun X => shiftAt T T' Φ f a e.as X) fun {X Y} u =>
      shift_square T T' Φ f (q := ((σ.value r).obj e).map u)
        (M' := ((τ.value (r + 1)).obj ⟨I.join r e.as⟩).map (((Canon.DiscTuple.prepend A r).obj a).map u))
        (M := ((σ.value (r + 1)).obj ⟨I.join r e.as⟩).map (((Canon.DiscTuple.prepend A r).obj a).map u))
        ((((T'.comparison r).hom.app a).app e).naturality u)
        ((((T.comparison r).hom.app a).app e).naturality u)
        (homAt_natural f e.as u) (homAt_natural f (I.join r e.as) _))
    fun {x y} p => NatTrans.ext (funext fun X =>
      shift_square T T' Φ f (q := ((σ.value r).map p).app X)
        (M' := ((τ.value (r + 1)).map
          ((FundamentalGroupoid.map (I.join r)).map p)).app (Fin.cons a X))
        (M := ((σ.value (r + 1)).map
          ((FundamentalGroupoid.map (I.join r)).map p)).app (Fin.cons a X))
        (congrArg (fun t => t.app X) (((T'.comparison r).hom.app a).naturality p))
        (congrArg (fun t => t.app X) (((T.comparison r).hom.app a).naturality p))
        (congrArg (fun t => t.app X) ((f.iso r).hom.naturality p))
        (congrArg (fun t => t.app (Fin.cons a X))
          ((f.iso (r + 1)).hom.naturality ((FundamentalGroupoid.map (I.join r)).map p))))
  relabel_comm {r} τ' := by
    ext e X
    refine shift_square T T' Φ f (congrArg Iso.hom (T'.comparison_relabel τ' e.as a X))
      (congrArg Iso.hom (T.comparison_relabel τ' e.as a X)) (homAt_relabel f τ' e.as X) ?_
    exact carry_comp Φ f (carry_cast Φ f _ _) (homAt_relabel f _ _ _)
  fuse_comm r := by
    ext e X
    obtain ⟨b, c, U, rfl⟩ : ∃ b c U, Fin.cons b (Fin.cons c U) = X :=
      ⟨X 0, X 1, fun i => X i.succ.succ, funext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))⟩
    refine shift_square T T' Φ f (congrArg Iso.hom (T'.comparison_fuse e.as a b c U))
      (congrArg Iso.hom (T.comparison_fuse e.as a b c U)) (homAt_fuse f e.as _) ?_
    exact carry_comp Φ f (carry_cast Φ f _ _) (carry_comp Φ f (homAt_relabel f _ _ _)
      (carry_comp Φ f (homAt_fuse f _ _) (carry_comp Φ f (carry_cast Φ f _ _)
        (homAt_relabel f _ _ _))))
  unit_comm r := by
    ext e X
    refine shift_square T T' Φ f (congrArg Iso.hom (T'.comparison_unit e.as a X))
      (congrArg Iso.hom (T.comparison_unit e.as a X)) (homAt_unit f e.as X) ?_
    exact carry_comp Φ f (carry_cast Φ f _ _) (carry_comp Φ f (homAt_unit f _ _)
      (carry_comp Φ f (carry_cast Φ f _ _) (homAt_relabel f _ _ _)))

/-- If `τ` is a factorization homology, each acting object commutes with the functor that carries
`τ` to `σ`, by an isomorphism which at the values of `τ` is that of the marked discs. -/
theorem exists_commutation (hτ : τ.IsFactorizationHomology) (hc : IsCocontinuousBilinear k act)
    (hc' : IsCocontinuousBilinear k act') (a : A) :
    ∃ ψ : act'.obj a ⋙ Φ.functor ≅ Φ.functor ⋙ act.obj a,
      ∀ {r : ℕ} (e : DiscEmbeddings o r) (X : Fin r → A),
        ψ.hom.app (τ.value.obj e X) = (shiftAt T T' Φ f a e X).hom := by
  have := hτ D
  have := Φ.linear
  have := Φ.preservesColimits
  have := (hc.cocontinuousLinear_left a).additive
  have := (hc.cocontinuousLinear_left a).linear
  have := (hc.cocontinuousLinear_left a).preservesColimits
  have := (hc'.cocontinuousLinear_left a).additive
  have := (hc'.cocontinuousLinear_left a).linear
  have := (hc'.cocontinuousLinear_left a).preservesColimits
  let P : D' ⟶ D := { functor := act'.obj a ⋙ Φ.functor }
  let Q : D' ⟶ D := { functor := Φ.functor ⋙ act.obj a }
  let η := (τ.postcompFunctor D).preimage (X := P) (Y := Q) (shiftHom T T' Φ f hc hc' a)
  refine ⟨η.iso, fun e X => ?_⟩
  exact congrArg (fun g => ((Canon.DiscCocone.Hom.iso g _).hom.app ⟨e⟩).app X)
    ((τ.postcompFunctor D).map_preimage (X := P) (Y := Q) (shiftHom T T' Φ f hc hc' a))

end FactorizationHomology.Bridge
