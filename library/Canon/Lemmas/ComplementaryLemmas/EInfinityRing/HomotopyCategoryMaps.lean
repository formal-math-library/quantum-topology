import Canon.Lemmas.ComplementaryLemmas.EInfinityRing.DerivedMaps
import Canon.Lemmas.ComplementaryLemmas.FreeEInfinity.Derived
import Mathlib.CategoryTheory.Localization.Predicate

/-!
# Maps in the homotopy category of `E∞` ring spaces

For a cofibrant replacement `Q A → A`, the maps from `A` to `B` in the category of `E∞` ring spaces
with the equivalences inverted are the path components of the space of strict maps from `Q A` to
`B`.

## Main definitions and results

* `ComplementaryLemmas.EInfinityRing.equivalences`: the equivalences of `E∞` ring spaces.
* `ComplementaryLemmas.EInfinityRing.homotopyClasses`: the path components of the spaces of maps from `Q`.
* `ComplementaryLemmas.EInfinityRing.exists_equiv_localization`: the maps in a localization.
-/

universe w v' u' u

open CategoryTheory DeltaGeneratedQuillen
open scoped Topology Topology.Homotopy unitInterval

namespace ComplementaryLemmas.EInfinityRing

open FreeEInfinity EInfinityRingSpace

section Paths

variable {X : Type*} [TopologicalSpace X]

private theorem mk_out (c : ZerothHomotopy X) : ZerothHomotopy.mk (Quotient.out c) = c :=
  Quotient.out_eq c

private theorem joined_of_mk_eq_mk {x y : X} (h : ZerothHomotopy.mk x = ZerothHomotopy.mk y) :
    Joined x y := by
  have h' := Quotient.exact h
  exact h'

/-- The part of a path before the time `s`. -/
private def pathBefore (γ : C(I, X)) (s : I) : C(I, X) :=
  ⟨fun t => γ (min s t), γ.continuous.comp (continuous_const.min continuous_id)⟩

private theorem pathBefore_zero (γ : C(I, X)) : pathBefore γ 0 = ContinuousMap.const I (γ 0) :=
  ContinuousMap.ext fun _ => congrArg (⇑γ) (min_eq_left unitInterval.nonneg')

private theorem pathBefore_one (γ : C(I, X)) : pathBefore γ 1 = γ :=
  ContinuousMap.ext fun _ => congrArg (⇑γ) (min_eq_right unitInterval.le_one')

private theorem continuous_pathBefore :
    Continuous fun y : I × C(I, X) => pathBefore y.2 y.1 := by
  have h : Continuous fun z : (I × C(I, X)) × I => z.1.2 (min z.1.1 z.2) :=
    Continuous.eval (continuous_snd.comp continuous_fst)
      ((continuous_fst.comp continuous_fst).min continuous_snd)
  exact ContinuousMap.continuous_of_continuous_uncurry _ h

private theorem joined_const (γ : C(I, X)) : Joined (ContinuousMap.const I (γ 0)) γ :=
  ⟨{ toFun := fun s => pathBefore γ s
     continuous_toFun := continuous_pathBefore.comp (continuous_id.prodMk continuous_const)
     source' := pathBefore_zero γ
     target' := pathBefore_one γ }⟩

private theorem homotopicRel_postcomp {Z Y : Type*} [TopologicalSpace Z] [TopologicalSpace Y]
    {S : Set Z} {f g : C(Z, Y)} (E : C(Y, X)) (h : f.HomotopicRel g S) :
    (E.comp f).HomotopicRel (E.comp g) S := by
  obtain ⟨H⟩ := h
  exact ⟨{ toContinuousMap := E.comp H.toContinuousMap
           map_zero_left := fun z => congrArg (⇑E) (H.map_zero_left z)
           map_one_left := fun z => congrArg (⇑E) (H.map_one_left z)
           prop' := fun t z hz => congrArg (⇑E) (H.prop' t z hz) }⟩

private theorem homotopicRel_const {Z : Type*} [TopologicalSpace Z] {S : Set Z}
    (f : C(Z, C(I, X))) (hS : ∀ z ∈ S, f z = ContinuousMap.const I (f z 0)) :
    (⟨fun z => ContinuousMap.const I (f z 0), ContinuousMap.continuous_const'.comp
      ((ContinuousEvalConst.continuous_eval_const (F := C(I, X)) 0).comp f.continuous)⟩ :
        C(Z, C(I, X))).HomotopicRel f S :=
  ⟨{ toFun := fun y => pathBefore (f y.2) y.1
     continuous_toFun := continuous_pathBefore.comp
      (continuous_fst.prodMk (f.continuous.comp continuous_snd))
     map_zero_left := fun z => pathBefore_zero (f z)
     map_one_left := fun z => pathBefore_one (f z)
     prop' := fun t z hz => ContinuousMap.ext fun v =>
      DFunLike.congr_fun (hS z hz) (min t v) }⟩

end Paths

/-- Evaluation at an element is injective on the maps in a localization, if the elements of the
functor come from maps that the localization makes natural. -/
private theorem injective_eval {C : Type*} [Category C] {D : Type u'} [Category.{v'} D]
    (L : C ⥤ D) {W : MorphismProperty C} [L.IsLocalization W] (F : C ⥤ Type w)
    (hF : W.IsInvertedBy F) {Q : C} (u : F.obj Q) (s : ∀ X, F.obj X → (Q ⟶ X))
    (hs : ∀ {X Y : C} (g : X ⟶ Y) (c : F.obj X), L.map (s Y (F.map g c)) = L.map (s X c ≫ g))
    (hu : L.map (s Q u) = 𝟙 (L.obj Q)) (B : C) :
    Function.Injective fun φ : L.obj Q ⟶ L.obj B =>
      (Localization.fac F hF L).hom.app B ((Localization.lift F hF L).map φ
        ((Localization.fac F hF L).inv.app Q u)) := by
  refine Function.LeftInverse.injective (g := fun c => L.map (s B c)) fun φ => ?_
  let G : D ⥤ Type w := Localization.lift F hF L
  let i : L ⋙ G ≅ F := Localization.fac F hF L
  let G' : D ⥤ Type (max w v') := G ⋙ uliftFunctor.{v'}
  let H : D ⥤ Type (max w v') := coyoneda.obj (Opposite.op (L.obj Q)) ⋙ uliftFunctor.{w}
  have hτ {X Y : C} (g : X ⟶ Y) (y : G.obj (L.obj X)) :
      L.map (s Y (i.hom.app Y (G.map (L.map g) y))) = L.map (s X (i.hom.app X y)) ≫ L.map g :=
    (congrArg (fun c => L.map (s Y c)) (ConcreteCategory.congr_hom (i.hom.naturality g) y)).trans
      ((hs g (i.hom.app X y)).trans (L.map_comp _ _))
  let τ : L ⋙ G' ⟶ L ⋙ H :=
    { app := fun X => ↾fun x : ULift.{v'} (G.obj (L.obj X)) =>
        (ULift.up (L.map (s X (i.hom.app X x.down))) : ULift.{w} (L.obj Q ⟶ L.obj X))
      naturality := fun X Y g => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact congrArg ULift.up (hτ g (ULift.down x)) }
  letI : Localization.Lifting L W (L ⋙ G') G' := ⟨Iso.refl _⟩
  letI : Localization.Lifting L W (L ⋙ H) H := ⟨Iso.refl _⟩
  let θ : G' ⟶ H := Localization.liftNatTrans L W (L ⋙ G') (L ⋙ H) G' H τ
  let t (Y : D) (y : G.obj Y) : L.obj Q ⟶ Y := ULift.down (θ.app Y (ULift.up y))
  have ht (X : C) (y : G.obj (L.obj X)) : t (L.obj X) y = L.map (s X (i.hom.app X y)) :=
    congrArg (fun f : G'.obj (L.obj X) ⟶ H.obj (L.obj X) =>
        (ULift.down (f (ULift.up y)) : L.obj Q ⟶ L.obj X))
      (Localization.liftNatTrans_app L W (L ⋙ G') (L ⋙ H) G' H τ X)
  let x : G.obj (L.obj Q) := i.inv.app Q u
  have hn : t (L.obj B) (G.map φ x) = t (L.obj Q) x ≫ φ :=
    congrArg (fun f : G'.obj (L.obj Q) ⟶ H.obj (L.obj B) =>
        (ULift.down (f (ULift.up x)) : L.obj Q ⟶ L.obj B))
      (θ.naturality φ)
  have hi : L.map (s Q (i.hom.app Q x)) = L.map (s Q u) :=
    congrArg (fun f : F.obj Q ⟶ F.obj Q => L.map (s Q (f u))) (i.inv_hom_id_app Q)
  have h0 : t (L.obj Q) x = 𝟙 (L.obj Q) := (ht Q x).trans (hi.trans hu)
  exact (ht B (G.map φ x)).symm.trans
    (hn.trans ((congrArg (fun z => z ≫ φ) h0).trans (Category.id_comp φ)))

variable {P : Operad.EInfinityPair.{u}}

/-- The value of paths at a time, as a map of `E∞` ring spaces. -/
private def evalHom (B : EInfinityRingSpace P) (t : I) :
    EInfinityRingSpace.Hom (functions I B) B where
  toContinuousMap := ⟨fun γ : C(I, B.carrier) => γ t,
    ContinuousEvalConst.continuous_eval_const (F := C(I, B.carrier)) t⟩
  isHom_add := fun _ _ => rfl
  isHom_mul := fun _ _ => rfl

/-- The constant paths, as a map of `E∞` ring spaces. -/
private def constHom (B : EInfinityRingSpace P) :
    EInfinityRingSpace.Hom B (functions I B) where
  toContinuousMap := ⟨fun b : B.carrier => ContinuousMap.const I b,
    ContinuousMap.continuous_const'⟩
  isHom_add := fun _ _ => rfl
  isHom_mul := fun _ _ => rfl

private theorem isEquivalence_constHom (B : EInfinityRingSpace P) :
    EInfinityRingSpace.Hom.IsEquivalence (constHom B) := by
  unfold EInfinityRingSpace.Hom.IsEquivalence
  refine ⟨⟨fun x y h => ?_, fun y => ?_⟩, fun _ _ => ⟨fun a b h => ?_, fun b => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep x
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    have h' := congrArg (fun c => (evalHom B 0).toContinuousMap.onPathComponents c) h
    exact h'
  · obtain ⟨γ, rfl⟩ := Quotient.exists_rep y
    exact ⟨ZerothHomotopy.mk ((evalHom B 0).toContinuousMap γ), Quotient.sound (joined_const γ)⟩
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep a
    obtain ⟨q, rfl⟩ := Quotient.exists_rep b
    have h' := Quotient.exact h
    exact Quotient.sound (homotopicRel_postcomp (evalHom B 0).toContinuousMap h')
  · obtain ⟨p, rfl⟩ := Quotient.exists_rep b
    exact ⟨Quotient.mk _ ⟨(evalHom B 0).toContinuousMap.comp p.1,
        fun z hz => congrArg (⇑(evalHom B 0).toContinuousMap) (p.2 z hz)⟩,
      Quotient.sound (homotopicRel_const p.1 fun z hz => (p.2 z hz).trans
        (congrArg (fun γ : C(I, B.carrier) => ContinuousMap.const I (γ 0)) (p.2 z hz)).symm)⟩

variable (P) in
/-- The equivalences of `E∞` ring spaces. -/
def equivalences : MorphismProperty (EInfinityRingSpace P) := fun _ _ f =>
  EInfinityRingSpace.Hom.IsEquivalence f

/-- The path components of the spaces of maps from `Q`. -/
def homotopyClasses (Q : EInfinityRingSpace P) : EInfinityRingSpace P ⥤ Type u where
  obj B := ZerothHomotopy (Q.Hom B)
  map g := ↾(postcomp Q g).onPathComponents
  map_id B := by
    ext c
    exact Quotient.inductionOn c fun _ => rfl
  map_comp f g := by
    ext c
    exact Quotient.inductionOn c fun _ => rfl

/-- Equivalences induce bijections on the path components of spaces of maps from `Q A`. -/
theorem isInvertedBy_homotopyClasses (A : EInfinityRingSpace P) :
    (equivalences P).IsInvertedBy (homotopyClasses (cofibrantReplacement A).ring) := fun _ _ _ hw =>
  (isIso_iff_bijective _).2 (isPiBijective_postcomp hw).1

/-- Maps from `Q A` that are joined by a path are the two ends of a map to the ring space of
paths. -/
theorem exists_map_to_paths {A B : EInfinityRingSpace P}
    {f g : EInfinityRingSpace.Hom (cofibrantReplacement A).ring B} (h : Joined f g) :
    ∃ F : (cofibrantReplacement A).ring ⟶ functions I B,
      F ≫ (evalHom B 0 : functions I B ⟶ B) = f ∧
        F ≫ (evalHom B 1 : functions I B ⟶ B) = g := by
  obtain ⟨γ⟩ := h
  let c : C(I^(Fin 1), EInfinityRingSpace.Hom (cofibrantReplacement A).ring B) :=
    ⟨fun t => γ (t 0), γ.continuous.comp (continuous_apply 0)⟩
  obtain ⟨r, hr⟩ := exists_liftRing (p := .id B) (b := ⟨fun s => c s, by fun_prop⟩) (c := c)
    (fun _ _ c h => ⟨c, h, rfl⟩) fun _ => rfl
  let k : C(I, I^(Fin 1)) := ⟨fun t _ => t, by fun_prop⟩
  let S := liftSet (.id B) (⟨fun s => c s, by fun_prop⟩) c
  let q := S.snd
  let F : EInfinityRingSpace.Hom (cofibrantReplacement A).ring (functions I B) :=
    { toContinuousMap := ⟨fun x => (q.toContinuousMap (r.toContinuousMap x)).comp k,
        (ContinuousMap.continuous_precomp k).comp
          (q.toContinuousMap.continuous.comp r.toContinuousMap.continuous)⟩
      isHom_add := fun o y => congrArg (ContinuousMap.comp · k)
        ((congrArg _ (r.isHom_add o y)).trans (q.isHom_add o _))
      isHom_mul := fun o y => congrArg (ContinuousMap.comp · k)
        ((congrArg _ (r.isHom_mul o y)).trans (q.isHom_mul o _)) }
  have hF (t : I) (x) : (evalHom B t).toContinuousMap (F.toContinuousMap x) =
      (γ t).toContinuousMap x :=
    ((r.toContinuousMap x).2.1 (k t)).trans (congrArg (γ t).toContinuousMap (hr x))
  have hext {f g : EInfinityRingSpace.Hom (cofibrantReplacement A).ring B}
      (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) : f = g := by
    obtain ⟨a, _, _⟩ := f
    obtain ⟨b, _, _⟩ := g
    obtain rfl : a = b := ContinuousMap.ext h
    rfl
  exact ⟨F, hext fun x => (hF 0 x).trans (congrArg (fun f => f.toContinuousMap x) γ.source),
    hext fun x => (hF 1 x).trans (congrArg (fun f => f.toContinuousMap x) γ.target)⟩

variable {D : Type u'} [Category.{v'} D] (L : EInfinityRingSpace P ⥤ D)
  [L.IsLocalization (equivalences P)] {Q A B : EInfinityRingSpace P}

/-- The two ends of a map to the ring space of paths agree in a localization. -/
theorem map_evalHom_eq (F : Q ⟶ functions I B) (s t : I) :
    L.map (F ≫ (evalHom B s : functions I B ⟶ B)) =
      L.map (F ≫ (evalHom B t : functions I B ⟶ B)) := by
  let c : B ⟶ functions I B := constHom B
  let e (t : I) : functions I B ⟶ B := evalHom B t
  have hc : IsIso (L.map c) :=
    Localization.inverts L (equivalences P) _ (isEquivalence_constHom B)
  have he : L.map (e s) = L.map (e t) := by
    rw [← cancel_epi (L.map c), ← L.map_comp, ← L.map_comp]
    rfl
  exact (L.map_comp _ _).trans ((congrArg (L.map F ≫ ·) he).trans (L.map_comp _ _).symm)

/-- The maps from `A` to `B` in a localization at the equivalences are the path components of the
space of maps from `Q A` to `B`. -/
theorem exists_equiv_localization (A B : EInfinityRingSpace P) :
    ∃ e : ZerothHomotopy (EInfinityRingSpace.Hom (cofibrantReplacement A).ring B) ≃
        (L.obj A ⟶ L.obj B),
      ∀ f : (cofibrantReplacement A).ring ⟶ B,
        L.map (cofibrantReplacement A).proj ≫ e (.mk f) = L.map f := by
  let Q := (cofibrantReplacement A).ring
  let p : Q ⟶ A := (cofibrantReplacement A).proj
  have hQ := isInvertedBy_homotopyClasses A
  have hmap {B : EInfinityRingSpace P} {f g : Q ⟶ B} (h : Joined (X := Q.Hom B) f g) :
      L.map f = L.map g := by
    obtain ⟨F, rfl, rfl⟩ := exists_map_to_paths h
    exact map_evalHom_eq L F 0 1
  have hp' : IsIso (L.map p) :=
    Localization.inverts L (equivalences P) _ (cofibrantReplacement A).isPiBijective_proj
  let u : (homotopyClasses Q).obj Q := ZerothHomotopy.mk (.id Q)
  let s (X : EInfinityRingSpace P) (c : (homotopyClasses Q).obj X) : Q ⟶ X := Quotient.out c
  have hs (X) (c : (homotopyClasses Q).obj X) : (homotopyClasses Q).map (s X c) u = c := mk_out c
  let ev (φ : L.obj Q ⟶ L.obj B) : (homotopyClasses Q).obj B :=
    (Localization.fac _ hQ L).hom.app B ((Localization.lift _ hQ L).map φ
      ((Localization.fac _ hQ L).inv.app Q u))
  have hev : Function.Injective ev := injective_eval L (homotopyClasses Q) hQ u s
    (fun {X Y} g c => hmap (joined_of_mk_eq_mk ((mk_out _).trans
      (congrArg ((homotopyClasses Q).map g) (hs X c)).symm)))
    ((hmap (joined_of_mk_eq_mk (mk_out u))).trans (L.map_id Q)) B
  let ψ : ZerothHomotopy (Q.Hom B) → (L.obj Q ⟶ L.obj B) :=
    Quotient.lift (fun f : Q ⟶ B => L.map f) fun _ _ h => hmap h
  have hψ : Function.LeftInverse ev ψ := fun c => Quotient.inductionOn c fun f =>
    (ConcreteCategory.congr_hom ((Localization.fac _ hQ L).hom.naturality f)
      ((Localization.fac _ hQ L).inv.app Q u)).trans (congrArg ((homotopyClasses Q).map f)
        (ConcreteCategory.congr_hom ((Localization.fac _ hQ L).inv_hom_id_app Q) u))
  exact ⟨Equiv.trans ⟨ψ, ev, hψ, hψ.rightInverse_of_injective hev⟩ (asIso (L.map p)).homFromEquiv,
    fun f => (asIso (L.map p)).hom_inv_id_assoc _⟩

end ComplementaryLemmas.EInfinityRing
