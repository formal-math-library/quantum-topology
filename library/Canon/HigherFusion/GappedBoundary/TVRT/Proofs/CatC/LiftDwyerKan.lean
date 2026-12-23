/-
Lifts of Dwyer–Kan equivalences.
-/
import Canon.HigherFusion.GappedBoundary.TVRT.Proofs.Truncated.Lifted

/-!
# Dwyer–Kan equivalences in a larger universe

A map of small n-uple simplicial spaces that is a Dwyer–Kan equivalence stays one in every larger
universe.

## Main result

* `FurtherProofs.CatC.isDwyerKanEquivalence_uliftFunctor`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.NUpleSimplicialSpace CobordismLurie.AnyUniverse FurtherProofs.TVRT

universe u

noncomputable section

namespace FurtherProofs.CatC

/-- Equivalent objects have equivalent images in a target of the lift. -/
theorem isEquivalentObj_of_uliftFunctor : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{0} n}
    {Y : NUpleSimplicialSpace.{u} n} (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ Y) {x y : X.Obj},
    IsEquivalentObj X x y → IsEquivalentObj Y (objMap φ (ULift.up x)) (objMap φ (ULift.up y))
  | 0, _, _, φ, _, _, h =>
    congrArg (fun c => SSet.mapπ₀ (φ.app (op (zeroIndex 0))) (uliftπ₀ c)) h
  | n + 1, X, Y, φ, x, y, ⟨u, v, ⟨t, h₁, h₂, h₃⟩, s, k₁, k₂, k₃⟩ => by
    let q (a b : X.Obj) : Quot (IsEquivalentObj (X.homSpace a b)) → Quot (IsEquivalentObj
        (Y.homSpace (objMap φ (ULift.up a)) (objMap φ (ULift.up b)))) :=
      Quot.map (fun r => objMap (homSpaceTo φ a b) (ULift.up r)) fun _ _ =>
        isEquivalentObj_of_uliftFunctor (homSpaceTo φ a b)
    have key (a b : X.Obj) (t : (X.compSpace a b a).Obj) :
        ∃ t' : (Y.compSpace (objMap φ (ULift.up a)) (objMap φ (ULift.up b))
            (objMap φ (ULift.up a))).Obj,
          Quot.mk _ (objMap (Y.compFirst _ _ _) t') =
              q a b (Quot.mk _ (objMap (X.compFirst a b a) t)) ∧
            Quot.mk _ (objMap (Y.compSecond _ _ _) t') =
              q b a (Quot.mk _ (objMap (X.compSecond a b a) t)) ∧
            Quot.mk _ (objMap (Y.compComposite _ _ _) t') =
              q a a (Quot.mk _ (objMap (X.compComposite a b a) t)) := by
      obtain ⟨h₁, h₂, h₃⟩ := map_sides φ a b a (op (zeroIndex n))
      exact ⟨(compSpaceTo φ a b a (op (zeroIndex n))).app (op ⦋0⦌) (ULift.up t),
        congrArg (fun g => Quot.mk _ (g.app (op ⦋0⦌) (ULift.up t))) h₁.symm,
        congrArg (fun g => Quot.mk _ (g.app (op ⦋0⦌) (ULift.up t))) h₂.symm,
        congrArg (fun g => Quot.mk _ (g.app (op ⦋0⦌) (ULift.up t))) h₃.symm⟩
    have hq (a : X.Obj) : q a a (Quot.mk _ (X.idHom a)) =
        Quot.mk _ (Y.idHom (objMap φ (ULift.up a))) :=
      congrArg (Quot.mk _) (objMap_homSpaceTo_idHom φ a)
    obtain ⟨t', e₁, e₂, e₃⟩ := key x y t
    obtain ⟨s', l₁, l₂, l₃⟩ := key y x s
    exact ⟨q x y u, q y x v,
      ⟨t', e₁.trans (congrArg _ h₁), e₂.trans (congrArg _ h₂), e₃.trans ((congrArg _ h₃).trans
        (hq x))⟩,
      s', l₁.trans (congrArg _ k₁), l₂.trans (congrArg _ k₂), l₃.trans ((congrArg _ k₃).trans
        (hq y))⟩

/-- The identity map induces isomorphisms between the spaces of arrows of equal objects. -/
theorem isIso_homSpaceMapOfEq_id {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 1)} {x y x' y' : Y.Obj}
    (hx : x = x') (hy : y = y') : IsIso (homSpaceMapOfEq (𝟙 Y) (x := x) (y := y) hx hy) := by
  subst hx hy
  exact (homSpaceMapOfEq_id x y rfl rfl).symm ▸ inferInstance

/-- The maps out of lifted homotopy fibre products, followed by a map of cospans, are natural. -/
private theorem map_hoPullbackUliftTo_comp {X Y Z X' Y' Z' : SSet.{0}} {f : X ⟶ Z} {g : Y ⟶ Z}
    {f' : X' ⟶ Z'} {g' : Y' ⟶ Z'} {A B C A' B' C' A'' B'' C'' : SSet.{u}} {p : A ⟶ C} {q : B ⟶ C}
    {p' : A' ⟶ C'} {q' : B' ⟶ C'} {p'' : A'' ⟶ C''} {q'' : B'' ⟶ C''}
    {α : SSet.uliftFunctor.{u}.obj X ⟶ A} {β : SSet.uliftFunctor.{u}.obj Y ⟶ B}
    {γ : SSet.uliftFunctor.{u}.obj Z ⟶ C} {hf : SSet.uliftFunctor.{u}.map f ≫ γ = α ≫ p}
    {hg : SSet.uliftFunctor.{u}.map g ≫ γ = β ≫ q} {α' : SSet.uliftFunctor.{u}.obj X' ⟶ A'}
    {β' : SSet.uliftFunctor.{u}.obj Y' ⟶ B'} {γ' : SSet.uliftFunctor.{u}.obj Z' ⟶ C'}
    {hf' : SSet.uliftFunctor.{u}.map f' ≫ γ' = α' ≫ p'}
    {hg' : SSet.uliftFunctor.{u}.map g' ≫ γ' = β' ≫ q'}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {c : Z ⟶ Z'} {ha : f ≫ c = a ≫ f'} {hb : g ≫ c = b ≫ g'}
    {a' : A' ⟶ A''} {b' : B' ⟶ B''} {c' : C' ⟶ C''} {ha' : p' ≫ c' = a' ≫ p''}
    {hb' : q' ≫ c' = b' ≫ q''}
    {a'' : A ⟶ A''} {b'' : B ⟶ B''} {c'' : C ⟶ C''} {ha'' : p ≫ c'' = a'' ≫ p''}
    {hb'' : q ≫ c'' = b'' ≫ q''}
    (e₁ : SSet.uliftFunctor.{u}.map a ≫ α' ≫ a' = α ≫ a'')
    (e₂ : SSet.uliftFunctor.{u}.map b ≫ β' ≫ b' = β ≫ b'')
    (e₃ : SSet.uliftFunctor.{u}.map c ≫ γ' ≫ c' = γ ≫ c'') :
    SSet.uliftFunctor.{u}.map (hoPullback.map a b c ha hb) ≫
        hoPullbackUliftTo α' β' γ' hf' hg' ≫ hoPullback.map a' b' c' ha' hb' =
      hoPullbackUliftTo α β γ hf hg ≫ hoPullback.map a'' b'' c'' ha'' hb'' := by
  rw [hoPullbackUliftTo, hoPullbackUliftTo, Category.assoc, map_hoPullbackUlift_assoc,
    Category.assoc, hoPullback.map_comp, hoPullback.map_comp, hoPullback.map_comp]
  exact congrArg (hoPullbackUlift f g ≫ ·) (hoPullback.map_congr _ _ e₁ e₂ e₃)

/-- The ends of the image of an edge. -/
private theorem ends_comp_curryMap {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (g : X ⟶ Y) :
    lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
          ((curryMap g).app (op ⦋0⦌) ⊗ₘ (curryMap g).app (op ⦋0⦌)) =
      (curryMap g).app (op ⦋1⦌) ≫ lift (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Y.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
  ext : 1 <;> simp

/-- The degenerate images of a pair of objects. -/
private theorem points_comp_curryMap {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (g : X ⟶ Y)
    {x y : X.Obj} {x' y' : Y.Obj} (hx : objMap g x = x') (hy : objMap g y = y') :
    lift (X.objPoint x) (X.objPoint y) ≫
        ((curryMap g).app (op ⦋0⦌) ⊗ₘ (curryMap g).app (op ⦋0⦌)) =
      𝟙 _ ≫ lift (Y.objPoint x') (Y.objPoint y') := by
  subst hx hy
  ext : 1 <;> simp [objPoint_comp_curryMap]

/-- The spaces of arrows of a lift, with named ends, are natural. -/
theorem whiskerRight_homSpaceMap {n : ℕ} {X Y : NUpleSimplicialSpace.{0} (n + 1)}
    {X' Y' : NUpleSimplicialSpace.{u} (n + 1)} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    {φ : X ⋙ SSet.uliftFunctor.{u} ⟶ X'} {ψ : Y ⋙ SSet.uliftFunctor.{u} ⟶ Y'}
    (e : Functor.whiskerRight f SSet.uliftFunctor.{u} ≫ ψ = φ ≫ f') (x y : X.Obj)
    (hx : objMap ψ (ULift.up (objMap f x)) = objMap f' (objMap φ (ULift.up x)))
    (hy : objMap ψ (ULift.up (objMap f y)) = objMap f' (objMap φ (ULift.up y))) :
    Functor.whiskerRight (homSpaceMap f x y) SSet.uliftFunctor.{u} ≫
        homSpaceTo ψ (objMap f x) (objMap f y) ≫ homSpaceMapOfEq (𝟙 Y') hx hy =
      homSpaceTo φ x y ≫ homSpaceMap f' (objMap φ (ULift.up x)) (objMap φ (ULift.up y)) := by
  ext K : 2
  refine map_hoPullbackUliftTo_comp (ha := ?_) (hb := ?_) (ha' := ?_) (hb' := ?_) (ha'' := ?_)
    (hb'' := ?_) (NatTrans.congr_app e (op ((consFunctor n).obj (⦋1⦌, K.unop)))) rfl ?_
  · exact NatTrans.congr_app (ends_comp_curryMap f) K
  · exact NatTrans.congr_app (points_comp_curryMap f rfl rfl) K
  · exact NatTrans.congr_app (ends_comp_curryMap (𝟙 Y')) K
  · exact NatTrans.congr_app (points_comp_curryMap (𝟙 Y') hx hy) K
  · exact NatTrans.congr_app (ends_comp_curryMap f') K
  · exact NatTrans.congr_app (points_comp_curryMap f' rfl rfl) K
  have e0 := NatTrans.congr_app e (op ((consFunctor n).obj (⦋0⦌, K.unop)))
  refine hom_ext _ _ ?_ ?_
  · exact congrArg (SSet.uliftFunctor.{u}.map (fst _ _) ≫ ·) e0
  · exact congrArg (SSet.uliftFunctor.{u}.map (snd _ _) ≫ ·) e0

/-- A map isomorphic to the lift of a Dwyer–Kan equivalence is one. -/
theorem isDwyerKanEquivalence_of_uliftFunctor : ∀ {n : ℕ} {X Y : NUpleSimplicialSpace.{0} n}
    {X' Y' : NUpleSimplicialSpace.{u} n} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (φ : X ⋙ SSet.uliftFunctor.{u} ⟶ X') (ψ : Y ⋙ SSet.uliftFunctor.{u} ⟶ Y') [IsIso φ] [IsIso ψ],
    Functor.whiskerRight f SSet.uliftFunctor.{u} ≫ ψ = φ ≫ f' →
      IsDwyerKanEquivalence f → IsDwyerKanEquivalence f'
  | 0, _, _, _, _, f, f', φ, ψ, _, _, e, hf => by
    have h : f' = inv φ ≫ Functor.whiskerRight f SSet.uliftFunctor.{u} ≫ ψ :=
      (IsIso.eq_inv_comp φ).2 e.symm
    rw [h]
    exact (isWeakEquivalence_of_isIso ((inv φ).app _)).comp
      ((CobordismGeneral.Localisation.isWeakEquivalence_uliftFunctor_map hf).comp
        (isWeakEquivalence_of_isIso (ψ.app _)))
  | n + 1, X, Y, X', Y', f, f', φ, ψ, _, _, e, ⟨h₁, h₂⟩ => by
    have he (x : X.Obj) : objMap ψ (ULift.up (objMap f x)) = objMap f' (objMap φ (ULift.up x)) :=
      congrArg (fun t => t.app (op ⦋0⦌) (ULift.up x))
        (NatTrans.congr_app e (op (zeroIndex (n + 1))))
    refine ⟨fun y => ?_, fun x y => ?_⟩
    · obtain ⟨⟨y⟩, rfl⟩ := ((isIso_iff_bijective ((ψ.app (op (zeroIndex (n + 1)))).app
        (op ⦋0⦌))).1 inferInstance).2 y
      obtain ⟨x, hx⟩ := h₁ y
      exact ⟨objMap φ (ULift.up x), he x ▸ isEquivalentObj_of_uliftFunctor ψ hx⟩
    · obtain ⟨⟨x⟩, rfl⟩ := ((isIso_iff_bijective ((φ.app (op (zeroIndex (n + 1)))).app
        (op ⦋0⦌))).1 inferInstance).2 x
      obtain ⟨⟨y⟩, rfl⟩ := ((isIso_iff_bijective ((φ.app (op (zeroIndex (n + 1)))).app
        (op ⦋0⦌))).1 inferInstance).2 y
      have := isIso_homSpaceTo φ x y
      have := isIso_homSpaceTo ψ (objMap f x) (objMap f y)
      have := isIso_homSpaceMapOfEq_id (he x) (he y)
      exact isDwyerKanEquivalence_of_uliftFunctor (homSpaceTo φ x y)
        (homSpaceTo ψ (objMap f x) (objMap f y) ≫ homSpaceMapOfEq (𝟙 Y') (he x) (he y))
        (whiskerRight_homSpaceMap e x y (he x) (he y)) (h₂ x y)

/-- **Dwyer–Kan equivalences** of small n-uple simplicial spaces stay Dwyer–Kan equivalences in a
larger universe. -/
theorem isDwyerKanEquivalence_uliftFunctor {n : ℕ} {X Y : NUpleSimplicialSpace.{0} n} {f : X ⟶ Y}
    (hf : IsDwyerKanEquivalence f) :
    IsDwyerKanEquivalence (Functor.whiskerRight f SSet.uliftFunctor.{u, 0}) :=
  isDwyerKanEquivalence_of_uliftFunctor (𝟙 _) (𝟙 _) ((Category.comp_id _).trans
    (Category.id_comp _).symm) hf

end FurtherProofs.CatC
