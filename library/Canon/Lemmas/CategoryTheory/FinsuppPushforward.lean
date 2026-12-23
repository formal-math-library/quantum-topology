import Canon.Lemmas.CategoryTheory.FinsuppFunctor
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Adjunction.Additive

/-!
# An exact left adjoint of restriction

Let `ι : K ⥤ K'` and `π₁ π₂ : K' ⥤ K` be functors with natural maps `a ⟶ π₁ (ι y)` and
`y ⟶ π₂ (ι y)` through which the maps `ι y ⟶ x` are the pairs of maps `a ⟶ π₁ x` and
`y ⟶ π₂ x`, as for adjoining a fixed point by a coproduct. Then restriction along `ι` of functors
to modules has the left adjoint `T ↦ (x ↦ Hom(a, π₁ x) →₀ T (π₂ x))`, which is exact.

## Main definitions

* `CategoryTheory.Functor.finsuppPushforward`
* `CategoryTheory.Functor.finsuppPushforwardAdjunction`
-/

universe u

open CategoryTheory Opposite Limits

noncomputable section

namespace CategoryTheory.Functor

attribute [local instance 2000] hasLimits_moduleCat_succ

variable {K K' : Type (u + 1)} [Category.{u} K] [Category.{u} K'] {R : Type u} [CommRing R]

variable (R) in
/-- The functor `T ↦ (x ↦ Hom(a, π₁ x) →₀ T (π₂ x))`. -/
def finsuppPushforward (π₁ π₂ : K' ⥤ K) (a : K) :
    (K ⥤ ModuleCat.{u + 1} R) ⥤ (K' ⥤ ModuleCat.{u + 1} R) where
  obj T := finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T)
  map t := finsuppProdMap _ (whiskerLeft π₂ t)
  map_id T := finsuppProd_hom_ext fun x q m => by
    rw [finsuppProdMap_single]
    rfl
  map_comp s t := finsuppProd_hom_ext fun x q m => by
    rw [finsuppProdMap_single]
    refine Eq.trans ?_ (congrArg ((finsuppProdMap _ _).app x) (finsuppProdMap_single _ _ x q m)).symm
    rw [finsuppProdMap_single]
    rfl

/-- The pushforward of a map keeps monomorphisms. -/
theorem mono_finsuppPushforward_map (π₁ π₂ : K' ⥤ K) (a : K)
    {T T' : K ⥤ ModuleCat.{u + 1} R} (t : T ⟶ T') [Mono t] :
    Mono ((finsuppPushforward R π₁ π₂ a).map t) := by
  have (x : K') : Mono (((finsuppPushforward R π₁ π₂ a).map t).app x) := by
    rw [ModuleCat.mono_iff_injective]
    exact Finsupp.mapRange_injective _ (map_zero _)
      ((ModuleCat.mono_iff_injective (t.app (π₂.obj x))).1 inferInstance)
  exact NatTrans.mono_of_mono_app _

variable {π₁ π₂ : K' ⥤ K} {a : K} {ι : K ⥤ K'} (inl : (Functor.const K).obj a ⟶ ι ⋙ π₁)
  (inr : 𝟭 K ⟶ ι ⋙ π₂)
  (hbij : ∀ y x, Function.Bijective fun g : ι.obj y ⟶ x =>
    ((inl.app y ≫ π₁.map g, inr.app y ≫ π₂.map g) : (a ⟶ π₁.obj x) × (y ⟶ π₂.obj x)))

omit hbij in
/-- The first map is natural. -/
theorem inl_app_comp {y y' : K} (g : y ⟶ y') {z : K} (h : π₁.obj (ι.obj y') ⟶ z) :
    (inl.app y : a ⟶ π₁.obj (ι.obj y)) ≫ π₁.map (ι.map g) ≫ h = inl.app y' ≫ h := by
  rw [← Category.assoc]
  exact congrArg (· ≫ h) ((inl.naturality g).symm.trans (Category.id_comp _))

omit hbij in
/-- The second map is natural. -/
theorem inr_app_comp {y y' : K} (g : y ⟶ y') {z : K} (h : π₂.obj (ι.obj y') ⟶ z) :
    (inr.app y : y ⟶ π₂.obj (ι.obj y)) ≫ π₂.map (ι.map g) ≫ h = g ≫ inr.app y' ≫ h := by
  rw [← Category.assoc, ← Category.assoc g]
  exact congrArg (· ≫ h) (inr.naturality g).symm

/-- The map out of `ι (π₂ x)` which a map `a ⟶ π₁ x` and the identity give. -/
def pushforwardLift {x : K'} (f : a ⟶ π₁.obj x) : ι.obj (π₂.obj x) ⟶ x :=
  ((hbij (π₂.obj x) x).2 (f, 𝟙 _)).choose

theorem pushforwardLift_spec {x : K'} (f : a ⟶ π₁.obj x) :
    inl.app (π₂.obj x) ≫ π₁.map (pushforwardLift inl inr hbij f) = f ∧
      inr.app (π₂.obj x) ≫ π₂.map (pushforwardLift inl inr hbij f) = 𝟙 _ :=
  Prod.ext_iff.1 ((hbij (π₂.obj x) x).2 (f, 𝟙 _)).choose_spec

/-- The lift is natural in `x`. -/
theorem pushforwardLift_naturality {x x' : K'} (h : x ⟶ x') (f : a ⟶ π₁.obj x) :
    ι.map (π₂.map h) ≫ pushforwardLift inl inr hbij (f ≫ π₁.map h) =
      pushforwardLift inl inr hbij f ≫ h := by
  obtain ⟨h1, h2⟩ := pushforwardLift_spec inl inr hbij f
  obtain ⟨h1', h2'⟩ := pushforwardLift_spec inl inr hbij (f ≫ π₁.map h)
  apply (hbij _ _).1
  refine Prod.ext ?_ ?_
  · dsimp only
    rw [π₁.map_comp, inl_app_comp, h1', π₁.map_comp, ← Category.assoc, h1]
  · dsimp only
    rw [π₂.map_comp, inr_app_comp, π₂.map_comp]
    erw [h2', Category.comp_id, reassoc_of% h2]

/-- The map `T ⟶ ι ⋙ N` which a map out of a pushforward gives. -/
def pushforwardRestrict {T : K ⥤ ModuleCat.{u + 1} R} {N : K' ⥤ ModuleCat.{u + 1} R}
    (ψ : finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T) ⟶ N) : T ⟶ ι ⋙ N where
  app y := ModuleCat.ofHom <| (ψ.app (ι.obj y)).hom.comp
    ((Finsupp.lsingle (α := a ⟶ π₁.obj (ι.obj y)) (inl.app y)).comp (T.map (inr.app y)).hom)
  naturality y y' g := by
    ext m
    let q : (π₁ ⋙ coyoneda.obj (op a)).obj (ι.obj y) := inl.app y
    let n : (π₂ ⋙ T).obj (ι.obj y) := T.map (inr.app y) m
    have h1 : (π₁ ⋙ coyoneda.obj (op a)).map (ι.map g) q = inl.app y' :=
      (inl.naturality g).symm.trans (Category.id_comp (inl.app y'))
    have e : T.map g ≫ T.map (inr.app y') = T.map (inr.app y) ≫ T.map (π₂.map (ι.map g)) :=
      (T.map_comp _ _).symm.trans ((congrArg T.map (inr.naturality g)).trans (T.map_comp _ _))
    have h2 : (π₂ ⋙ T).map (ι.map g) n = T.map (inr.app y') (T.map g m) :=
      (congr($e m)).symm
    have h := congr($(ψ.naturality (ι.map g)) (Finsupp.single q n))
    change ψ.app (ι.obj y') ((finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T)).map (ι.map g)
      (Finsupp.single q n)) = N.map (ι.map g) (ψ.app (ι.obj y) (Finsupp.single q n)) at h
    rw [finsuppProd_map_single, h1, h2] at h
    exact h

/-- The value of `pushforwardRestrict`. -/
theorem pushforwardRestrict_app {T : K ⥤ ModuleCat.{u + 1} R} {N : K' ⥤ ModuleCat.{u + 1} R}
    (ψ : finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T) ⟶ N) (y : K) (m : T.obj y) :
    (pushforwardRestrict inl inr ψ).app y m = ψ.app (ι.obj y)
      (Finsupp.single (α := a ⟶ π₁.obj (ι.obj y)) (inl.app y) (T.map (inr.app y) m)) :=
  rfl

/-- The map out of a pushforward which a map `T ⟶ ι ⋙ N` gives. -/
def pushforwardDesc {T : K ⥤ ModuleCat.{u + 1} R} {N : K' ⥤ ModuleCat.{u + 1} R}
    (φ : T ⟶ ι ⋙ N) : finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T) ⟶ N where
  app x := ModuleCat.ofHom <| Finsupp.lsum R fun f : a ⟶ π₁.obj x =>
    (N.map (pushforwardLift inl inr hbij f)).hom.comp (φ.app (π₂.obj x)).hom
  naturality x x' h := by
    refine ModuleCat.hom_ext <| Finsupp.lhom_ext fun (f : a ⟶ π₁.obj x) m => ?_
    let S (z : K') := Finsupp.lsum R fun f : a ⟶ π₁.obj z =>
      (N.map (pushforwardLift inl inr hbij f)).hom.comp (φ.app (π₂.obj z)).hom
    change S x' ((finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T)).map h (Finsupp.single f m)) =
      N.map h (S x (Finsupp.single f m))
    rw [finsuppProd_map_single]
    refine (Finsupp.lsum_single _ _ _ _).trans ?_
    refine Eq.trans ?_ (congrArg (N.map h) (Finsupp.lsum_single _ _ _ _)).symm
    change N.map (pushforwardLift inl inr hbij (f ≫ π₁.map h))
        (φ.app (π₂.obj x') (T.map (π₂.map h) m)) =
      N.map h (N.map (pushforwardLift inl inr hbij f) (φ.app (π₂.obj x) m))
    have hφ : φ.app (π₂.obj x') (T.map (π₂.map h) m) =
        N.map (ι.map (π₂.map h)) (φ.app (π₂.obj x) m) :=
      congr($(φ.naturality (π₂.map h)) m)
    rw [hφ, ← ConcreteCategory.comp_apply, ← N.map_comp, pushforwardLift_naturality, N.map_comp]
    rfl

/-- `pushforwardDesc` on generators. -/
theorem pushforwardDesc_single {T : K ⥤ ModuleCat.{u + 1} R} {N : K' ⥤ ModuleCat.{u + 1} R}
    (φ : T ⟶ ι ⋙ N) (x : K') (f : a ⟶ π₁.obj x) (m : T.obj (π₂.obj x)) :
    (pushforwardDesc inl inr hbij φ).app x (Finsupp.single f m) =
      N.map (pushforwardLift inl inr hbij f) (φ.app (π₂.obj x) m) :=
  Finsupp.lsum_single _ _ _ _

/-- The maps out of a pushforward are the maps into a restriction. -/
def finsuppPushforwardHomEquiv (T : K ⥤ ModuleCat.{u + 1} R) (N : K' ⥤ ModuleCat.{u + 1} R) :
    (finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T) ⟶ N) ≃ (T ⟶ ι ⋙ N) where
  toFun := pushforwardRestrict inl inr
  invFun := pushforwardDesc inl inr hbij
  left_inv ψ := by
    refine finsuppProd_hom_ext fun x (f : a ⟶ π₁.obj x) m => ?_
    obtain ⟨h1, h2⟩ := pushforwardLift_spec inl inr hbij f
    rw [pushforwardDesc_single, pushforwardRestrict_app]
    let q : (π₁ ⋙ coyoneda.obj (op a)).obj (ι.obj (π₂.obj x)) := inl.app (π₂.obj x)
    let n : (π₂ ⋙ T).obj (ι.obj (π₂.obj x)) := T.map (inr.app (π₂.obj x)) m
    have hq : (π₁ ⋙ coyoneda.obj (op a)).map (pushforwardLift inl inr hbij f) q = f := h1
    have e : T.map (inr.app (π₂.obj x)) ≫ T.map (π₂.map (pushforwardLift inl inr hbij f)) = 𝟙 _ :=
      (T.map_comp _ _).symm.trans ((congrArg T.map h2).trans (T.map_id _))
    have hn : (π₂ ⋙ T).map (pushforwardLift inl inr hbij f) n = m := congr($e m)
    have h := congr($(ψ.naturality (pushforwardLift inl inr hbij f)) (Finsupp.single q n))
    change ψ.app x ((finsuppProd (π₁ ⋙ coyoneda.obj (op a)) (π₂ ⋙ T)).map
      (pushforwardLift inl inr hbij f) (Finsupp.single q n)) =
        N.map (pushforwardLift inl inr hbij f) (ψ.app _ (Finsupp.single q n)) at h
    rw [finsuppProd_map_single, hq, hn] at h
    exact h.symm
  right_inv φ := by
    ext y m
    change (pushforwardRestrict inl inr (pushforwardDesc inl inr hbij φ)).app y m = φ.app y m
    rw [pushforwardRestrict_app, pushforwardDesc_single]
    have hφ : φ.app (π₂.obj (ι.obj y)) (T.map (inr.app y) m) =
        N.map (ι.map (inr.app y)) (φ.app y m) := congr($(φ.naturality (inr.app y)) m)
    rw [hφ, ← ConcreteCategory.comp_apply, ← N.map_comp]
    obtain ⟨h1, h2⟩ := pushforwardLift_spec inl inr hbij (x := ι.obj y) (inl.app y)
    have hid : ι.map (inr.app y) ≫ pushforwardLift inl inr hbij (x := ι.obj y) (inl.app y) =
        𝟙 _ := by
      apply (hbij _ _).1
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [π₁.map_comp, inl_app_comp, π₁.map_id]
        erw [Category.comp_id]
        exact h1
      · dsimp only
        rw [π₂.map_comp, inr_app_comp, π₂.map_id]
        erw [h2]
        rfl
    rw [hid, N.map_id]
    rfl

/-- The pushforward is left adjoint to restriction along `ι`. -/
def finsuppPushforwardAdjunction :
    finsuppPushforward R π₁ π₂ a ⊣ (whiskeringLeft K K' (ModuleCat.{u + 1} R)).obj ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := finsuppPushforwardHomEquiv inl inr hbij
      homEquiv_naturality_left_symm := fun {T T' N} t φ => by
        refine finsuppProd_hom_ext fun x (f : a ⟶ π₁.obj x) m => ?_
        change (pushforwardDesc inl inr hbij (t ≫ φ)).app x (Finsupp.single f m) =
          (pushforwardDesc inl inr hbij φ).app x
            ((finsuppProdMap (π₁ ⋙ coyoneda.obj (op a)) (whiskerLeft π₂ t)).app x
              (Finsupp.single f m))
        rw [finsuppProdMap_single, pushforwardDesc_single, pushforwardDesc_single]
        rfl
      homEquiv_naturality_right := fun ψ g => rfl }

include inl inr hbij in
/-- The pushforward is exact. -/
theorem preservesFiniteLimits_finsuppPushforward :
    (finsuppPushforward R π₁ π₂ a).Additive ∧
      PreservesFiniteLimits (finsuppPushforward R π₁ π₂ a) ∧
      PreservesFiniteColimits (finsuppPushforward R π₁ π₂ a) := by
  have adj := finsuppPushforwardAdjunction (R := R) inl inr hbij
  have hc : PreservesColimitsOfSize.{0, 0} (finsuppPushforward R π₁ π₂ a) :=
    adj.leftAdjoint_preservesColimits
  have : (finsuppPushforward R π₁ π₂ a).Additive := adj.left_adjoint_additive
  have hc' : PreservesFiniteColimits (finsuppPushforward R π₁ π₂ a) :=
    PreservesColimitsOfSize.preservesFiniteColimits _
  refine ⟨this, ?_, hc'⟩
  rw [Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono]
  intro S hS
  have := hS.mono_f
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).1 hc' S hS).1,
    mono_finsuppPushforward_map π₁ π₂ a S.f⟩

end CategoryTheory.Functor
