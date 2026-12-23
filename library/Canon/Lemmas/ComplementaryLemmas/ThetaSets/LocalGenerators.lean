import Canon.AlgebraicTopology.Theta.Enrichment.Generators
import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
import Mathlib.CategoryTheory.Localization.Bousfield

/-!
# Generators that are local for a `Θ`-set

A map `A → B` is local for `X` when every map `A → X` extends along it in exactly one way. Let `X`
be a `Θ_{n+1}`-set such that no map `J × B → X` depends on `J`, the interval. Then the local maps
are stable under the pushout-product with the boundary of `J`, and every pushout-product with an end
point of `J` is local. A Segal map is local when the cells of `X` can be glued in exactly one way.
-/

open CategoryTheory Limits Opposite

namespace ComplementaryLemmas.ThetaSets

section Local

variable {C : Type*} [Category* C] (P : ObjectProperty C) {A B D : C} {f : A ⟶ B} {g : A ⟶ D}
  [HasPushout f g]

/-- The cobase change of a local map is local. -/
theorem isLocal_pushout_inr (hf : P.isLocal f) : P.isLocal (pushout.inr f g) := by
  refine fun Z hZ => ⟨fun a b h => pushout.hom_ext ((hf Z hZ).1 ?_) h, fun a => ?_⟩
  · change pushout.inr f g ≫ a = pushout.inr f g ≫ b at h
    change f ≫ pushout.inl f g ≫ a = f ≫ pushout.inl f g ≫ b
    rw [pushout.condition_assoc, pushout.condition_assoc, h]
  · obtain ⟨b, hb⟩ := (hf Z hZ).2 (g ≫ a)
    exact ⟨pushout.desc b a hb, pushout.inr_desc _ _ _⟩

/-- The cobase change of a local map is local. -/
theorem isLocal_pushout_inl (hg : P.isLocal g) : P.isLocal (pushout.inl f g) := by
  refine fun Z hZ => ⟨fun a b h => pushout.hom_ext h ((hg Z hZ).1 ?_), fun a => ?_⟩
  · change pushout.inl f g ≫ a = pushout.inl f g ≫ b at h
    change g ≫ pushout.inr f g ≫ a = g ≫ pushout.inr f g ≫ b
    rw [← pushout.condition_assoc, ← pushout.condition_assoc, h]
  · obtain ⟨b, hb⟩ := (hg Z hZ).2 (f ≫ a)
    exact ⟨pushout.desc a b hb.symm, pushout.inl_desc _ _ _⟩

end Local

variable {n : ℕ} {X A B : (Theta (n + 1))ᵒᵖ ⥤ Type}

/-- The free-living isomorphism `J` as a `Θ_{n+1}`-set. -/
abbrev freeIso (n : ℕ) : (Theta (n + 1))ᵒᵖ ⥤ Type := Theta.interval n (Codiscrete Bool)

/-- `X` ignores isomorphisms: a map `J × B → X` does not depend on `J`. -/
def IgnoresIsos (X : (Theta (n + 1))ᵒᵖ ⥤ Type) : Prop :=
  ∀ ⦃B : (Theta (n + 1))ᵒᵖ ⥤ Type⦄ (F : freeIso n ⨯ B ⟶ X) (T : (Theta (n + 1))ᵒᵖ)
    (k k' : (freeIso n).obj T) (b : B.obj T),
    F.app T (FunctorToTypes.prodMk k b) = F.app T (FunctorToTypes.prodMk k' b)

theorem exists_eq_prodMk {T : (Theta (n + 1))ᵒᵖ} (p : (A ⨯ B).obj T) :
    ∃ a b, p = FunctorToTypes.prodMk a b :=
  ⟨(prod.fst : A ⨯ B ⟶ A).app T p, (prod.snd : A ⨯ B ⟶ B).app T p,
    FunctorToTypes.prod_ext' _ _ _ _ _ (FunctorToTypes.prodMk_fst _ _).symm
      (FunctorToTypes.prodMk_snd _ _).symm⟩

theorem lift_app_apply {D : (Theta (n + 1))ᵒᵖ ⥤ Type} (f : D ⟶ A) (g : D ⟶ B)
    (T : (Theta (n + 1))ᵒᵖ) (d : D.obj T) :
    (prod.lift f g).app T d = FunctorToTypes.prodMk (f.app T d) (g.app T d) := by
  refine FunctorToTypes.prod_ext' _ _ _ _ _ ?_ ?_
  · rw [← NatTrans.comp_app_apply, prod.lift_fst, FunctorToTypes.prodMk_fst]
  · rw [← NatTrans.comp_app_apply, prod.lift_snd, FunctorToTypes.prodMk_snd]

/-- The constant map to the first end point of `J`. -/
def toFreeIso (B : (Theta (n + 1))ᵒᵖ ⥤ Type) : B ⟶ freeIso n where
  app _ := TypeCat.ofHom fun _ => (Functor.const _).obj ⟨false⟩

/-- The projection `J × B → B` is local. -/
theorem IgnoresIsos.isLocal_snd (hX : IgnoresIsos X) (B : (Theta (n + 1))ᵒᵖ ⥤ Type) :
    (ObjectProperty.singleton X).isLocal (prod.snd : freeIso n ⨯ B ⟶ B) := by
  rintro _ ⟨⟩
  have hs : prod.lift (toFreeIso B) (𝟙 B) ≫ prod.snd = 𝟙 B := prod.lift_snd _ _
  refine ⟨fun a b h => ?_, fun F => ⟨prod.lift (toFreeIso B) (𝟙 B) ≫ F, ?_⟩⟩
  · change prod.snd ≫ a = prod.snd ≫ b at h
    rw [← Category.id_comp a, ← hs, Category.assoc, h, ← Category.assoc, hs, Category.id_comp]
  · ext T p
    obtain ⟨k, b, rfl⟩ := exists_eq_prodMk p
    refine Eq.trans ?_ (hX F T ((toFreeIso B).app T b) k b)
    change F.app T ((prod.lift (toFreeIso B) (𝟙 B)).app T
      ((prod.snd : freeIso n ⨯ B ⟶ B).app T _)) = _
    rw [FunctorToTypes.prodMk_snd, lift_app_apply]
    rfl

variable {K L : (Theta (n + 1))ᵒᵖ ⥤ Type}

/-- A pushout-product is local when its first map is, times any `Θ`-set. -/
theorem isLocal_pushoutProduct_of_left {P : ObjectProperty ((Theta (n + 1))ᵒᵖ ⥤ Type)}
    {e : K ⟶ L} (i : A ⟶ B) (he : ∀ D : (Theta (n + 1))ᵒᵖ ⥤ Type,
      P.isLocal (Limits.prod.map e (𝟙 D))) : P.isLocal (Theta.pushoutProduct e i) := by
  refine P.isLocal.of_precomp _ _ (isLocal_pushout_inl P (he A)) ?_
  rw [Theta.pushoutProduct, pushout.inl_desc]
  exact he B

/-- A pushout-product is local when its second map is, times `K` and times `L`. -/
theorem isLocal_pushoutProduct_of_right {P : ObjectProperty ((Theta (n + 1))ᵒᵖ ⥤ Type)}
    (e : K ⟶ L) {i : A ⟶ B} (hK : P.isLocal (Limits.prod.map (𝟙 K) i))
    (hL : P.isLocal (Limits.prod.map (𝟙 L) i)) : P.isLocal (Theta.pushoutProduct e i) := by
  refine P.isLocal.of_precomp _ _ (isLocal_pushout_inr P hK) ?_
  rw [Theta.pushoutProduct, pushout.inr_desc]
  exact hL

/-- The pushout-product of an end point of `J` with any map is local. -/
theorem IgnoresIsos.isLocal_endPoint (hX : IgnoresIsos X) (ε : Bool) (i : A ⟶ B) :
    (ObjectProperty.singleton X).isLocal
      (Theta.pushoutProduct (Theta.intervalMap n fun _ : PUnit => ε) i) := by
  refine isLocal_pushoutProduct_of_left i fun D => ?_
  refine MorphismProperty.of_postcomp _ _ _ (hX.isLocal_snd D) ?_
  rw [prod.map_snd, Category.comp_id]
  have : IsIso (prod.snd : Theta.interval n (Discrete PUnit) ⨯ D ⟶ D) := by
    refine (NatTrans.isIso_iff_isIso_app _).2 fun T => (isIso_iff_bijective _).2
      ⟨fun p q h => FunctorToTypes.prod_ext' _ _ _ _ _ (Functor.punit_ext' _ _) h, fun d => ?_⟩
    exact ⟨FunctorToTypes.prodMk ((Functor.const _).obj ⟨⟨⟩⟩) d, FunctorToTypes.prodMk_snd _ _⟩
  exact ObjectProperty.isLocal_of_isIso _ _

/-- The product of `J` with a local map is local. -/
theorem IgnoresIsos.isLocal_map (hX : IgnoresIsos X) {i : A ⟶ B}
    (hi : (ObjectProperty.singleton X).isLocal i) :
    (ObjectProperty.singleton X).isLocal (Limits.prod.map (𝟙 (freeIso n)) i) := by
  refine MorphismProperty.of_postcomp _ _ _ (hX.isLocal_snd B) ?_
  rw [prod.map_snd]
  exact MorphismProperty.comp_mem _ _ _ (hX.isLocal_snd A) hi

/-- The constant map to an end point of `J`. -/
def toBoundary (b : Bool) (D : (Theta (n + 1))ᵒᵖ ⥤ Type) :
    D ⟶ Theta.interval n (Discrete Bool) where
  app _ := TypeCat.ofHom fun _ => (Functor.const _).obj ⟨b⟩

/-- The end point of `J` in which a cell of the boundary lies. -/
def side {T : (Theta (n + 1))ᵒᵖ} (k : (Theta.interval n (Discrete Bool)).obj T) : Bool :=
  ((show ComposableArrows (Discrete Bool) _ from k).obj 0).as

theorem eq_const_side {T : (Theta (n + 1))ᵒᵖ} (k : (Theta.interval n (Discrete Bool)).obj T) :
    k = (Functor.const _).obj ⟨side k⟩ := by
  refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
  exact (Discrete.ext (Discrete.eq_of_hom ((show ComposableArrows (Discrete Bool) _ from k).map
    (homOfLE (Fin.zero_le _))))).symm

theorem side_map {S T : (Theta (n + 1))ᵒᵖ} (φ : S ⟶ T)
    (k : (Theta.interval n (Discrete Bool)).obj S) :
    side ((Theta.interval n (Discrete Bool)).map φ k) = side k := by
  conv_lhs => rw [eq_const_side k]
  rfl

/-- Two maps `B → X`, one for each end point of `J`, are a map `∂J × B → X`. -/
noncomputable def boundaryDesc (m : Bool → (B ⟶ X)) :
    Theta.interval n (Discrete Bool) ⨯ B ⟶ X where
  app T := TypeCat.ofHom fun p =>
    (m (side ((prod.fst : Theta.interval n (Discrete Bool) ⨯ B ⟶ _).app T p))).app T
      ((prod.snd : Theta.interval n (Discrete Bool) ⨯ B ⟶ _).app T p)
  naturality S T φ := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    have h1 := NatTrans.naturality_apply
      (prod.fst : Theta.interval n (Discrete Bool) ⨯ B ⟶ _) φ p
    have h2 := NatTrans.naturality_apply
      (prod.snd : Theta.interval n (Discrete Bool) ⨯ B ⟶ _) φ p
    refine (congrArg₂ (fun k b => (m (side k)).app T b) h1 h2).trans ?_
    rw [side_map]
    exact NatTrans.naturality_apply _ _ _

theorem lift_boundaryDesc (m : Bool → (B ⟶ X)) (b : Bool) :
    prod.lift (toBoundary b B) (𝟙 B) ≫ boundaryDesc m = m b := by
  ext T x
  change (boundaryDesc m).app T ((prod.lift (toBoundary b B) (𝟙 B)).app T x) = _
  rw [lift_app_apply]
  refine (congrArg₂ (fun k b => (m (side k)).app T b) (FunctorToTypes.prodMk_fst _ _)
    (FunctorToTypes.prodMk_snd _ _)).trans ?_
  rfl

theorem boundary_hom_ext {f g : Theta.interval n (Discrete Bool) ⨯ B ⟶ X}
    (h : ∀ b, prod.lift (toBoundary b B) (𝟙 B) ≫ f = prod.lift (toBoundary b B) (𝟙 B) ≫ g) :
    f = g := by
  ext T p
  obtain ⟨k, x, rfl⟩ := exists_eq_prodMk p
  have hk : (prod.lift (toBoundary (side k) B) (𝟙 B)).app T x = FunctorToTypes.prodMk k x := by
    rw [lift_app_apply]
    exact congrArg (FunctorToTypes.prodMk · x) (eq_const_side k).symm
  have := DFunLike.congr_fun (congrArg (fun f => (f.app T).hom) (h (side k))) x
  change f.app T ((prod.lift (toBoundary (side k) B) (𝟙 B)).app T x) =
    g.app T ((prod.lift (toBoundary (side k) B) (𝟙 B)).app T x) at this
  rwa [hk] at this

/-- The product of the boundary of `J` with a local map is local. -/
theorem isLocal_boundary_map {P : ObjectProperty ((Theta (n + 1))ᵒᵖ ⥤ Type)} {i : A ⟶ B}
    (hi : P.isLocal i) :
    P.isLocal (Limits.prod.map (𝟙 (Theta.interval n (Discrete Bool))) i) := by
  have key : ∀ b, prod.lift (toBoundary b A) (𝟙 A) ≫ Limits.prod.map (𝟙 _) i =
      i ≫ prod.lift (toBoundary b B) (𝟙 B) := fun b => by
    rw [prod.lift_map, prod.comp_lift, Category.comp_id, Category.comp_id, Category.id_comp]
    rfl
  refine fun Z hZ => ⟨fun f g h => boundary_hom_ext fun b => (hi Z hZ).1 ?_, fun f => ?_⟩
  · change Limits.prod.map (𝟙 _) i ≫ f = Limits.prod.map (𝟙 _) i ≫ g at h
    change i ≫ prod.lift _ _ ≫ f = i ≫ prod.lift _ _ ≫ g
    rw [← Category.assoc, ← Category.assoc, ← key, Category.assoc, Category.assoc, h]
  · choose m hm using fun b => (hi Z hZ).2 (prod.lift (toBoundary b A) (𝟙 A) ≫ f)
    refine ⟨boundaryDesc m, boundary_hom_ext fun b => ?_⟩
    change prod.lift _ _ ≫ Limits.prod.map (𝟙 _) i ≫ boundaryDesc m = _
    rw [← Category.assoc, key, Category.assoc, lift_boundaryDesc]
    exact hm b

/-- The pushout-product of the boundary of `J` with a local map is local. -/
theorem IgnoresIsos.isLocal_boundary (hX : IgnoresIsos X) {i : A ⟶ B}
    (hi : (ObjectProperty.singleton X).isLocal i) :
    (ObjectProperty.singleton X).isLocal (Theta.pushoutProduct (Theta.intervalMap n id) i) :=
  isLocal_pushoutProduct_of_right _ (isLocal_boundary_map hi) (hX.isLocal_map hi)

/-- A `Θ`-set extends along the Segal map of a square in exactly one way when its cells can be glued
in exactly one way. -/
theorem isLocal_segalMap {m : ℕ} {X : (Theta m)ᵒᵖ ⥤ Type} (sq : Square (Theta m))
    (hu : ∀ x y : X.obj (op sq.X₄), X.map sq.f₂₄.op x = X.map sq.f₂₄.op y →
      X.map sq.f₃₄.op x = X.map sq.f₃₄.op y → x = y)
    (he : ∀ (x₂ : X.obj (op sq.X₂)) (x₃ : X.obj (op sq.X₃)),
      X.map sq.f₁₂.op x₂ = X.map sq.f₁₃.op x₃ →
        ∃ x, X.map sq.f₂₄.op x = x₂ ∧ X.map sq.f₃₄.op x = x₃) :
    (ObjectProperty.singleton X).isLocal (Theta.segalMap sq) := by
  rintro _ ⟨⟩
  refine ⟨fun g g' h => yonedaEquiv.injective (hu _ _ ?_ ?_), fun f => ?_⟩
  · change Theta.segalMap sq ≫ g = Theta.segalMap sq ≫ g' at h
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    have := congrArg (pushout.inl _ _ ≫ ·) h
    simpa only [Theta.segalMap, pushout.inl_desc_assoc] using congrArg yonedaEquiv this
  · change Theta.segalMap sq ≫ g = Theta.segalMap sq ≫ g' at h
    rw [yonedaEquiv_naturality, yonedaEquiv_naturality]
    have := congrArg (pushout.inr _ _ ≫ ·) h
    simpa only [Theta.segalMap, pushout.inr_desc_assoc] using congrArg yonedaEquiv this
  · obtain ⟨x, h₂, h₃⟩ := he (yonedaEquiv (pushout.inl _ _ ≫ f)) (yonedaEquiv (pushout.inr _ _ ≫ f))
      (by rw [yonedaEquiv_naturality, yonedaEquiv_naturality, pushout.condition_assoc])
    refine ⟨yonedaEquiv.symm x, pushout.hom_ext (yonedaEquiv.injective ?_)
      (yonedaEquiv.injective ?_)⟩
    · rw [Theta.segalMap, pushout.inl_desc_assoc, ← yonedaEquiv_naturality,
        Equiv.apply_symm_apply, h₂]
    · rw [Theta.segalMap, pushout.inr_desc_assoc, ← yonedaEquiv_naturality,
        Equiv.apply_symm_apply, h₃]

/-- Maps of shapes can be glued along a Segal covering. -/
theorem isLocal_segalMap_yoneda {m : ℕ} {sq : Square (Theta m)} (hsq : Theta.IsSegalCovering sq)
    (U : Theta m) : (ObjectProperty.singleton (yoneda.obj U)).isLocal (Theta.segalMap sq) :=
  isLocal_segalMap sq (fun _ _ h₂ h₃ => hsq.1.hom_ext h₂ h₃)
    fun x₂ x₃ h => ⟨hsq.1.desc x₂ x₃ h, hsq.1.inl_desc _ _ _, hsq.1.inr_desc _ _ _⟩

end ComplementaryLemmas.ThetaSets
