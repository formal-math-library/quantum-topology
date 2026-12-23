import Canon.Lemmas.ComplementaryLemmas.EtalePush.StalkMap
import Canon.Lemmas.EtaleDuality.Engine.Embedding
import Canon.Lemmas.EtaleDuality.Engine.UnitSheaf
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.Closed
import Canon.Lemmas.StatementNotions.EtaleCohomology.StrictlyLocal.RootsOfUnity

/-!
# Inverse images of the sheaf of the maps to the units

Let `k` be an algebraically closed field in which `ℓ` is invertible. The additive maps from a finite
ring `κ` of characteristic `ℓ` to the units of a scheme over `k` are locally constant. So the
inverse image of the sheaf of these maps along a morphism of schemes over `k` is the sheaf of these
maps.

## Main results

* `EtaleDuality.isIso_homEquiv_symm_of_locally`: a criterion for the inverse image of a sheaf.
* `EtaleDuality.isIso_homEquiv_symm_unitRestriction`: inverse images of the sheaf of the maps to the
  units.
-/

universe u

open CategoryTheory Limits Opposite Polynomial AlgebraicGeometry AlgebraicGeometry.Scheme
open ComplementaryLemmas StatementNotions

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace EtaleDuality

variable {κ : Type u} [CommRing κ] {X Y : Scheme.{u}}

/-- The projection of a geometric point of a base change. -/
theorem fiberPointSmallEtaleIso_hom_left {Ω : Type u} [Field Ω] [IsSepClosed Ω] (f : Y ⟶ X)
    (s : Spec (.of Ω) ⟶ Y) {V : X.Etale} (v : (pointSmallEtale (s ≫ f)).fiber.obj V) :
    ((fiberPointSmallEtaleIso f s).hom.app V v).left ≫ pullback.fst V.hom f = v.left := by
  have h : v = (((Over.mapPullbackAdj f).homEquiv (Over.mk s) V.toComma).symm
      ((fiberPointSmallEtaleIso f s).hom.app V v)) :=
    (((Over.mapPullbackAdj f).homEquiv (Over.mk s) V.toComma).symm_apply_apply v).symm
  conv_rhs => rw [h]
  rw [Adjunction.homEquiv_counit]
  simp

section Germs

variable {f : Y ⟶ X} {F : EtaleSheaf κ X} {G : EtaleSheaf κ Y} (φ : F ⟶ (EtaleSheaf.push κ f).obj G)

/-- The map of stalks that belongs to a morphism to a direct image. -/
theorem toPresheafFiber_pullStalkIso_inv {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Y) {V : X.Etale} (v : (pointSmallEtale (s ≫ f)).fiber.obj V) :
    (pointSmallEtale (s ≫ f)).toPresheafFiber V v F.obj ≫
      (EtaleSheaf.pullStalkIso κ f s).inv.app F ≫
        (EtaleSheaf.stalk κ s).map (((EtaleSheaf.pullPushAdj κ f).homEquiv F G).symm φ) =
    φ.hom.app (op V) ≫ (pointSmallEtale s).toPresheafFiber (f.etaleBaseChange.obj V)
      ((fiberPointSmallEtaleIso f s).hom.app V v) G.obj := by
  have := initiallySmall_elements_fiber f s
  let Φ := (pointSmallEtale s).comap f.etaleBaseChange (coverPreserving_etaleBaseChange f)
  let b : Φ ⟶ pointSmallEtale (s ≫ f) := ⟨(fiberPointSmallEtaleIso f s).hom⟩
  let α := (pointSmallEtale s).sheafFiberComapIso f.etaleBaseChange
    (coverPreserving_etaleBaseChange f) (ModuleCat.{u} κ)
  let adj := EtaleSheaf.pullPushAdj κ f
  let v' : Φ.fiber.obj V := (fiberPointSmallEtaleIso f s).hom.app V v
  have h₁ : (pointSmallEtale (s ≫ f)).toPresheafFiber V v F.obj ≫ b.sheafFiber.app F =
      Φ.toPresheafFiber V v' F.obj :=
    colimit.ι_desc _ _
  have h₂ : α.hom.app F ≫ (EtaleSheaf.stalk κ s).map ((adj.homEquiv F G).symm φ) =
      Φ.sheafFiber.map φ ≫ stalkMap (pointSmallEtale s) f.etaleBaseChange
        (coverPreserving_etaleBaseChange f) G := by
    rw [adj.homEquiv_counit, Functor.map_comp]
    exact ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (α.hom.naturality φ).symm).trans (Category.assoc _ _ _)))
  have h₃ : Φ.toPresheafFiber V v' F.obj ≫ Φ.sheafFiber.map φ =
      φ.hom.app (op V) ≫ Φ.toPresheafFiber V v' ((EtaleSheaf.push κ f).obj G).obj :=
    Φ.toPresheafFiber_naturality φ.hom V v'
  have h₄ := toPresheafFiber_stalkMap (pointSmallEtale s) f.etaleBaseChange
    (coverPreserving_etaleBaseChange f) G V v'
  calc
    _ = ((pointSmallEtale (s ≫ f)).toPresheafFiber V v F.obj ≫ b.sheafFiber.app F) ≫
        α.hom.app F ≫ (EtaleSheaf.stalk κ s).map ((adj.homEquiv F G).symm φ) :=
      (congrArg (_ ≫ ·) (Category.assoc (b.sheafFiber.app F) (α.hom.app F) _)).trans
        (Category.assoc _ _ _).symm
    _ = (Φ.toPresheafFiber V v' F.obj ≫ Φ.sheafFiber.map φ) ≫ stalkMap (pointSmallEtale s)
        f.etaleBaseChange (coverPreserving_etaleBaseChange f) G := by
      rw [h₁, h₂, Category.assoc]
    _ = _ := by
      rw [h₃, Category.assoc]
      exact congrArg (_ ≫ ·) h₄

/-- A criterion for the morphism from an inverse image that belongs to a morphism to a direct image
to be an isomorphism. -/
theorem isIso_homEquiv_symm_of_locally
    (h₁ : ∀ (V : X.Etale) (t : F.obj.obj (op V)) (w : (f.etaleBaseChange.obj V).left),
      w ∈ vanishingLocus (F := G) (V := f.etaleBaseChange.obj V) (φ.hom.app (op V) t) →
        pullback.fst V.hom f w ∈ vanishingLocus t)
    (h₂ : ∀ (W : Y.Etale) (r : G.obj.obj (op W)) (w : W.left), ∃ (V : X.Etale)
      (t : F.obj.obj (op V)) (Z : Y.Etale) (a : Z ⟶ W) (b : Z ⟶ f.etaleBaseChange.obj V),
        w ∈ Set.range a.left ∧ G.obj.map a.op r = G.obj.map b.op (φ.hom.app (op V) t)) :
    IsIso (((EtaleSheaf.pullPushAdj κ f).homEquiv F G).symm φ) := by
  refine EtaleSheaf.isIso_of_isIso_stalk κ _ fun {Ω} _ _ s ↦ ?_
  refine (isIso_comp_left_iff ((EtaleSheaf.pullStalkIso κ f s).inv.app F) _).1
    ((ConcreteCategory.isIso_iff_bijective _).2 ⟨?_, fun q ↦ ?_⟩)
  · refine (injective_iff_map_eq_zero (ModuleCat.Hom.hom _)).2 fun p hp ↦ ?_
    obtain ⟨V, v, t, rfl⟩ := (pointSmallEtale (s ≫ f)).toPresheafFiber_jointly_surjective p
    have h := (ConcreteCategory.congr_hom (toPresheafFiber_pullStalkIso_inv φ s v) t).symm.trans hp
    let x := (fiberPointSmallEtaleIso f s).hom.app V v
    have h' := h₁ V t _ ((toPresheafFiber_eq_zero_iff x.left (Over.w x) _).1 h)
    refine (toPresheafFiber_eq_zero_iff v.left (Over.w v) _).2 ?_
    rwa [← fiberPointSmallEtaleIso_hom_left f s v]
  · obtain ⟨W, w, r, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective q
    let x : Spec (.of Ω) ⟶ W.left := w.left
    obtain ⟨V, t, Z, a, b, ⟨z, hz⟩, h⟩ := h₂ W r (x default)
    obtain ⟨l, hl, -⟩ := exists_fac_of_etale_of_isSepClosed a.left x z hz
    have e : l ≫ Z.hom = s := by
      have e' : x ≫ W.hom = s := Over.w w
      rw [← e', ← hl, Category.assoc]
      exact congrArg (l ≫ ·) (MorphismProperty.Over.w a).symm
    let l' : (pointSmallEtale s).fiber.obj Z := Over.homMk l e
    have hl' : (pointSmallEtale s).fiber.map a l' = w := Over.OverMorphism.ext hl
    let v := (fiberPointSmallEtaleIso f s).inv.app V ((pointSmallEtale s).fiber.map b l')
    have hv : (fiberPointSmallEtaleIso f s).hom.app V v = (pointSmallEtale s).fiber.map b l' :=
      ConcreteCategory.congr_hom ((fiberPointSmallEtaleIso f s).inv_hom_id_app V) _
    have ha := ConcreteCategory.congr_hom ((pointSmallEtale s).toPresheafFiber_w a l' G.obj) r
    have hb := ConcreteCategory.congr_hom ((pointSmallEtale s).toPresheafFiber_w b l' G.obj)
      (φ.hom.app (op V) t)
    refine ⟨(pointSmallEtale (s ≫ f)).toPresheafFiber V v F.obj t, ?_⟩
    refine (ConcreteCategory.congr_hom (toPresheafFiber_pullStalkIso_inv φ s v) t).trans ?_
    refine (congr((pointSmallEtale s).toPresheafFiber _ $hv G.obj (φ.hom.app (op V) t))).trans ?_
    rw [← hl']
    exact hb.symm.trans ((congrArg _ h.symm).trans ha)

end Germs

section Units

variable (κ)

/-- The restriction of the maps to the units. -/
def unitRestriction (g : Y ⟶ X) : unitSheaf κ X ⟶ (EtaleSheaf.push κ g).obj (unitSheaf κ Y) :=
  ⟨{ app V := (unitFunctor κ).map (Scheme.Γ.map (pullback.fst V.unop.hom g).op)
     naturality V W f := by
      refine ((unitFunctor κ).map_comp _ _).symm.trans (Eq.trans (congrArg (unitFunctor κ).map ?_)
        ((unitFunctor κ).map_comp _ _))
      refine (Scheme.Γ.map_comp _ _).symm.trans (Eq.trans (congrArg Scheme.Γ.map
        (Quiver.Hom.unop_inj ?_)) (Scheme.Γ.map_comp _ _))
      exact (pullback.lift_fst _ _ _).symm }⟩

/-- Additive maps to the units of global functions that agree in a local ring agree near the
point. -/
theorem exists_unitFunctor_map_eq [Finite κ] {z : X} {r r' : HomModule κ (Additive Γ(X, ⊤)ˣ)}
    (h : (unitFunctor κ).map (X.presheaf.germ ⊤ z trivial) r =
      (unitFunctor κ).map (X.presheaf.germ ⊤ z trivial) r') :
    ∃ O : X.Opens, z ∈ O ∧ (unitFunctor κ).map (O.ι.appTop) r =
      (unitFunctor κ).map (O.ι.appTop) r' := by
  have h' (a : κ) : ∃ O : X.Opens, z ∈ O ∧ ∀ {O' : X.Opens}, O' ≤ O →
      O'.ι.appTop ((r a).toMul : Γ(X, ⊤)) = O'.ι.appTop ((r' a).toMul : Γ(X, ⊤)) := by
    have ha : X.presheaf.germ ⊤ z trivial ((r a).toMul : Γ(X, ⊤)) =
        X.presheaf.germ ⊤ z trivial ((r' a).toMul : Γ(X, ⊤)) :=
      congr(((show HomModule κ (Additive (X.presheaf.stalk z)ˣ) from $h) a).toMul)
    obtain ⟨O, hz, i, i', h⟩ := X.presheaf.germ_eq (U := ⊤) (V := ⊤) z trivial trivial _ _ ha
    obtain rfl := Subsingleton.elim i i'
    refine ⟨O, hz, fun {O'} hO' ↦ ?_⟩
    let j : O'.ι ''ᵁ ⊤ ⟶ O := homOfLE (by simpa using hO')
    rw [Scheme.Opens.ι_appTop, Subsingleton.elim (homOfLE _) (j ≫ i), op_comp, Functor.map_comp,
      CommRingCat.comp_apply, CommRingCat.comp_apply, h]
  choose O hO hOr using h'
  have := Fintype.ofFinite κ
  refine ⟨Finset.univ.inf O, ?_, ?_⟩
  · change z ∈ ((Finset.univ.inf O : X.Opens) : Set X)
    rw [TopologicalSpace.Opens.coe_finset_inf]
    simpa using hO
  · refine HomModule.ext fun a ↦ ?_
    exact congrArg Additive.ofMul (Units.ext (hOr a (Finset.inf_le (Finset.mem_univ a))))

variable {ℓ : ℕ} [Fact ℓ.Prime] [Algebra (ZMod ℓ) κ] {k : Type u} [Field k]

/-- The additive maps to the units of a local ring over an algebraically closed field are those to
the units of the field. -/
theorem isIso_unitFunctor_map [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {B : CommRingCat.{u}}
    [IsLocalRing B] (f : .of k ⟶ B) : IsIso ((unitFunctor κ).map f) := by
  let : Algebra k B := f.hom.toAlgebra
  let φ : Additive kˣ →+ Additive Bˣ := MonoidHom.toAdditive (Units.map (algebraMap k B : k →* B))
  have hφ : Function.Injective φ := Units.map_injective (algebraMap k B).injective
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun x y h ↦ HomModule.ext fun a ↦ hφ
    (congrArg (fun z : HomModule κ (Additive Bˣ) ↦ z a) h), fun (x : HomModule κ (Additive Bˣ)) ↦
      HomModule.exists_map_eq hφ x fun a ↦ ?_⟩
  have hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
  let y : Bˣ := (x a).toMul
  have hy : (y : B) ^ ℓ = 1 := congrArg (fun u : Additive Bˣ ↦ (u.toMul : B)) (x.nsmul_apply ℓ a)
  obtain ⟨z, hz, h⟩ := IsIntegrallyClosed.exists_isRoot_algebraMap_eq k k
    (monic_X_pow_sub_C 1 hℓ0) (x := IsLocalRing.residue B y) (by
      rw [map_sub, map_pow, aeval_X, aeval_C, map_one, ← map_pow, hy, map_one, sub_self])
  have hz : z ^ ℓ = 1 := by simpa [sub_eq_zero] using hz
  refine ⟨.ofMul (Units.ofPowEqOne z ℓ hz hℓ0), congrArg Additive.ofMul (Units.ext ?_)⟩
  refine eq_of_pow_eq_one_of_sub_mem_jacobson hℓ0 (by simpa using hℓ.isUnit.map (algebraMap k B))
    ?_ hy ?_
  · exact (map_pow (algebraMap k B) z ℓ).symm.trans (by rw [hz, map_one])
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, ← Ideal.Quotient.eq]
    exact h

/-- The constant maps to the units on a scheme over a field. -/
def unitConst (p : X ⟶ Spec (.of k)) : (unitFunctor κ).obj (.of k) ⟶ (unitFunctor κ).obj Γ(X, ⊤) :=
  (unitFunctor κ).map ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop)

theorem unitConst_comp (f : Y ⟶ X) (p : X ⟶ Spec (.of k)) :
    unitConst κ p ≫ (unitFunctor κ).map (f.appTop) = unitConst κ (f ≫ p) := by
  refine ((unitFunctor κ).map_comp _ _).symm.trans (congrArg (unitFunctor κ).map ?_)
  rw [Category.assoc, Scheme.Hom.comp_appTop]

theorem injective_unitConst [Nonempty X] (p : X ⟶ Spec (.of k)) :
    Function.Injective (unitConst κ p) := by
  intro (x : HomModule κ (Additive kˣ)) (y : HomModule κ (Additive kˣ)) h
  have : Nonempty (⊤ : X.Opens) := ‹Nonempty X›.map fun x ↦ ⟨x, trivial⟩
  let f : .of k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  refine HomModule.ext fun a ↦ Additive.toMul.injective (Units.map_injective f.hom.injective ?_)
  exact congr(((show HomModule κ (Additive Γ(X, ⊤)ˣ) from $h) a).toMul)

/-- The additive maps to the units are locally constant. -/
theorem exists_unitConst_eq [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) [Finite κ] (p : X ⟶ Spec (.of k))
    (r : (unitFunctor κ).obj Γ(X, ⊤)) (z : X) : ∃ (c : (unitFunctor κ).obj (.of k)) (O : X.Opens),
      z ∈ O ∧ (unitFunctor κ).map (O.ι.appTop) r = unitConst κ (O.ι ≫ p) c := by
  let f : .of k ⟶ Γ(X, ⊤) := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  have := isIso_unitFunctor_map κ hℓ (f ≫ X.presheaf.germ ⊤ z trivial)
  obtain ⟨c, hc⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 this).2
    ((unitFunctor κ).map (X.presheaf.germ ⊤ z trivial) r)
  obtain ⟨O, hO, h⟩ := exists_unitFunctor_map_eq κ (r := r) (r' := unitConst κ p c) (z := z) (by
    rw [← hc, Functor.map_comp]
    rfl)
  exact ⟨c, O, hO, h.trans (ConcreteCategory.congr_hom (unitConst_comp κ O.ι p) c)⟩

/-- Additive maps to the units that vanish on a scheme `Y` over `X` vanish near its image. -/
theorem exists_unitFunctor_map_eq_zero [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) [Finite κ]
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ X) {t : (unitFunctor κ).obj Γ(X, ⊤)}
    (ht : (unitFunctor κ).map (q.appTop) t = 0) (y : Y) :
    ∃ O : X.Opens, q y ∈ O ∧ (unitFunctor κ).map (O.ι.appTop) t = 0 := by
  obtain ⟨c, O, hO, h⟩ := exists_unitConst_eq κ hℓ p t (q y)
  refine ⟨O, hO, h.trans ?_⟩
  suffices c = 0 by rw [this, map_zero]
  have : Nonempty (q ⁻¹ᵁ O).toScheme := ⟨⟨y, hO⟩⟩
  refine injective_unitConst κ ((q ∣_ O) ≫ O.ι ≫ p) ?_
  have e : O.ι.appTop ≫ (q ∣_ O).appTop =
      q.appTop ≫ (q ⁻¹ᵁ O).ι.appTop := by
    rw [← Scheme.Hom.comp_appTop, morphismRestrict_ι, Scheme.Hom.comp_appTop]
  rw [map_zero, ← unitConst_comp, ModuleCat.comp_apply, ← h, ← ModuleCat.comp_apply,
    ← Functor.map_comp, e, Functor.map_comp, ModuleCat.comp_apply, ht, map_zero]

/-- The inverse image of the sheaf of the maps to the units on a scheme over an algebraically closed
field is the sheaf of these maps. -/
theorem isIso_homEquiv_symm_unitRestriction [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) [Finite κ]
    (p : X ⟶ Spec (.of k)) (f : Y ⟶ X) :
    IsIso (((EtaleSheaf.pullPushAdj κ f).homEquiv _ _).symm (unitRestriction κ f)) := by
  refine isIso_homEquiv_symm_of_locally _ (fun V t w ⟨W, g, hg, w', hw⟩ ↦ ?_) fun W r w ↦ ?_
  · let q : W.left ⟶ V.left := g.left ≫ pullback.fst V.hom f
    have hq : q w' = pullback.fst V.hom f w := congrArg (pullback.fst V.hom f) hw
    have ht : (unitFunctor κ).map q.appTop t = 0 := by
      rw [Scheme.Hom.comp_appTop, Functor.map_comp, ModuleCat.comp_apply]
      exact hg
    obtain ⟨O, hO, h⟩ := exists_unitFunctor_map_eq_zero κ hℓ (V.hom ≫ p) q ht w'
    exact ⟨openSubscheme V O, openInclusion V O, h, ⟨q w', hO⟩, hq⟩
  · obtain ⟨c, O, hO, h⟩ := exists_unitConst_eq κ hℓ (W.hom ≫ f ≫ p) r w
    let V : X.Etale := Scheme.Etale.mk (𝟙 X)
    let b : O.toScheme ⟶ pullback (𝟙 X) f :=
      pullback.lift (O.ι ≫ W.hom ≫ f) (O.ι ≫ W.hom) (by simp)
    have hb : b ≫ pullback.fst (𝟙 X) f = O.ι ≫ W.hom ≫ f := pullback.lift_fst _ _ _
    refine ⟨V, unitConst κ p c, openSubscheme W O, openInclusion W O,
      MorphismProperty.Over.homMk b (pullback.lift_snd _ _ _), ⟨⟨w, hO⟩, rfl⟩, h.trans ?_⟩
    have e : O.ι ≫ W.hom ≫ f ≫ p = b ≫ pullback.fst (𝟙 X) f ≫ p := by
      simp [← Category.assoc, hb]
    rw [e, ← unitConst_comp, ← unitConst_comp]
    rfl

end Units

end EtaleDuality
