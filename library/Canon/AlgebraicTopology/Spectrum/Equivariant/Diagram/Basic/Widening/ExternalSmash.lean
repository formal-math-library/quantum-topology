import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.Basic
import Mathlib.Topology.Instances.Shrink

noncomputable section

namespace ExternalSmashWidening

open CategoryTheory ContAction ContAction.Based OnePoint Topology

def signLine : GInnerProductSpace.{0, 0} (Multiplicative ℤ) where
  carrier := ℝ
  act := zpowersHom _ (LinearIsometryEquiv.neg ℝ)
  continuous_act _ := continuous_of_discreteTopology

abbrev signSphere : IGSpace (Multiplicative ℤ) ({signLine} : Set _) := GIsoCat.sphereFunctor _

section External

variable {G : Type} [Group G] [TopologicalSpace G] {𝒱 : Set (GInnerProductSpace.{0, 0} G)}

theorem bact_pt (K : Based G) (g : G) : act K g (pt K) = pt K :=
  (ConcreteCategory.congr_hom (K.hom.hom.comm g) PUnit.unit).symm

theorem bact_one (K : Based G) (a : K.right.obj.V) : act K 1 a = a := by
  simp [act, Action.ρ_one]

theorem bact_mul (K : Based G) (g h : G) (a : K.right.obj.V) :
    act K (g * h) a = act K g (act K h a) := by
  simp [act, map_mul, End.mul_def]

def smashMap {X Y X' Y' : Type*} {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'} (f : X → X')
    (k : Y → Y') (hf : f x₀ = x₀') (hk : k y₀ = y₀') :
    SmashProduct x₀ y₀ → SmashProduct x₀' y₀' :=
  Quot.map (Prod.map f k) fun p q ⟨hp, hq⟩ =>
    ⟨by rcases hp with h | h <;> simp [h, hf, hk], by rcases hq with h | h <;> simp [h, hf, hk]⟩

theorem continuous_smashMap {X Y X' Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace X'] [TopologicalSpace Y'] {x₀ : X} {y₀ : Y} {x₀' : X'} {y₀' : Y'}
    {f : X → X'} {k : Y → Y'} (hf : f x₀ = x₀') (hk : k y₀ = y₀') (hfc : Continuous f)
    (hkc : Continuous k) : Continuous (smashMap f k hf hk) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (hfc.prodMap hkc))

instance locallyCompactSpace_hom (V W : GIsoCat 𝒱) : LocallyCompactSpace (V ⟶ W) := by
  by_cases h : Nonempty (V ⟶ W)
  · obtain ⟨e₀⟩ := h
    let ι : (V ⟶ W) → (V.obj →L[ℝ] W.obj) := fun f =>
      (show V.obj ≃ₗᵢ[ℝ] W.obj from f).toLinearIsometry.toContinuousLinearMap
    have hrange : Set.range ι = ⋂ x : V.obj, {L : V.obj →L[ℝ] W.obj | ‖L x‖ = ‖x‖} := by
      ext L
      simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨f, rfl⟩ x
        exact (show V.obj ≃ₗᵢ[ℝ] W.obj from f).norm_map x
      · intro hL
        have hinj : Function.Injective (L : V.obj →ₗ[ℝ] W.obj) := fun x y hxy => by
          have h1 := hL (x - y)
          rw [map_sub] at h1
          have h2 : L x = L y := hxy
          rw [h2, sub_self, norm_zero] at h1
          exact sub_eq_zero.1 (norm_eq_zero.1 h1.symm)
        have hsurj : Function.Surjective (L : V.obj →ₗ[ℝ] W.obj) :=
          (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
            (show V.obj ≃ₗᵢ[ℝ] W.obj from e₀).toLinearEquiv.finrank_eq).1 hinj
        exact ⟨LinearIsometryEquiv.ofSurjective ⟨(L : V.obj →ₗ[ℝ] W.obj), hL⟩ hsurj,
          ContinuousLinearMap.ext fun _ => rfl⟩
    have hcl : Topology.IsClosedEmbedding ι :=
      ⟨⟨⟨rfl⟩, fun f g hfg => LinearIsometryEquiv.ext fun x => DFunLike.congr_fun hfg x⟩, by
        rw [hrange]
        exact isClosed_iInter fun x => isClosed_eq
          (continuous_norm.comp (ContinuousLinearMap.apply ℝ W.obj x).continuous)
          continuous_const⟩
    exact hcl.locallyCompactSpace
  · have : IsEmpty (V ⟶ W) := not_nonempty_iff.1 h
    infer_instance

instance locallyCompactSpace_sphere (V : GIsoCat 𝒱) :
    LocallyCompactSpace ((GIsoCat.sphereFunctor 𝒱).obj V).obj.right.obj.V :=
  inferInstanceAs (LocallyCompactSpace (OnePoint V.obj))

variable [DiscreteTopology G]

abbrev smashAction (A B : Based G) : ContAction TopCat.{0} G :=
  ⟨{ V := TopCat.of (SmashProduct (pt A) (pt B))
     ρ := { toFun g := TopCat.ofHom ⟨smashMap (act A g) (act B g) (bact_pt A g) (bact_pt B g),
              continuous_smashMap (bact_pt A g) (bact_pt B g) (act A g).continuous
                (act B g).continuous⟩
            map_one' := TopCat.ext fun z => by
              rcases z with ⟨x, y⟩
              change SmashProduct.mk _ _ (act A 1 x) (act B 1 y) = SmashProduct.mk _ _ x y
              rw [bact_one, bact_one]
            map_mul' g h := TopCat.ext fun z => by
              rcases z with ⟨x, y⟩
              change SmashProduct.mk _ _ (act A (g * h) x) (act B (g * h) y) =
                SmashProduct.mk _ _ (act A g (act A h x)) (act B g (act B h y))
              rw [bact_mul, bact_mul] } },
    ⟨continuous_prod_of_discrete_left.2 fun g => continuous_smashMap (bact_pt A g) (bact_pt B g)
      (act A g).continuous (act B g).continuous⟩⟩

abbrev smashBased (A B : Based G) : Based G :=
  Under.mk (ObjectProperty.homMk
    ⟨TopCat.ofHom (ContinuousMap.const _ (SmashProduct.base (pt A) (pt B))), fun g => by
      ext u
      change SmashProduct.mk _ _ (pt A) (pt B) =
        SmashProduct.mk _ _ (act A g (pt A)) (act B g (pt B))
      rw [bact_pt, bact_pt]⟩ : point G ⟶ smashAction A B)

variable (𝒱) in
def sphereSmashBi : IGBiSpace G 𝒱 where
  obj P := ⟨smashBased ((GIsoCat.sphereFunctor 𝒱).obj P.1).obj
    ((GIsoCat.sphereFunctor 𝒱).obj P.2).obj⟩
  map {P Q} f := ⟨⟨smashMap ((GIsoCat.sphereFunctor 𝒱).map f.1).1
      ((GIsoCat.sphereFunctor 𝒱).map f.2).1 ((GIsoCat.sphereFunctor 𝒱).map f.1).2
      ((GIsoCat.sphereFunctor 𝒱).map f.2).2,
    continuous_smashMap _ _ ((GIsoCat.sphereFunctor 𝒱).map f.1).1.continuous
      ((GIsoCat.sphereFunctor 𝒱).map f.2).1.continuous⟩, rfl⟩
  map_id P := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (𝟙 P.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (𝟙 P.2)).1 y) = SmashProduct.mk _ _ x y
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  map_comp {P Q R} f h := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (f.1 ≫ h.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (f.2 ≫ h.2)).1 y) = SmashProduct.mk _ _
        (((GIsoCat.sphereFunctor 𝒱).map h.1).1 (((GIsoCat.sphereFunctor 𝒱).map f.1).1 x))
        (((GIsoCat.sphereFunctor 𝒱).map h.2).1 (((GIsoCat.sphereFunctor 𝒱).map f.2).1 y))
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  continuous_map P Q := by
    have : LocallyCompactSpace (P ⟶ Q) :=
      inferInstanceAs (LocallyCompactSpace ((P.1 ⟶ Q.1) × (P.2 ⟶ Q.2)))
    have hev : ∀ (V V' : GIsoCat 𝒱), Continuous fun q : (V ⟶ V') × OnePoint V.obj =>
        ((GIsoCat.sphereFunctor 𝒱).map q.1).1 q.2 := fun V V' =>
      continuous_eval.comp ((continuous_subtype_val.comp
        (((GIsoCat.sphereFunctor 𝒱).continuous_map V V').comp continuous_fst)).prodMk
          continuous_snd)
    refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
    refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
    exact continuous_quot_mk.comp
      (((hev P.1 Q.1).comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd))).prodMk
      ((hev P.2 Q.2).comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_snd))))
  map_smul {P Q} g f := Arrows.hom_ext fun z => by
    rcases z with ⟨x, y⟩
    change SmashProduct.mk _ _ (((GIsoCat.sphereFunctor 𝒱).map (g • f.1)).1 x)
      (((GIsoCat.sphereFunctor 𝒱).map (g • f.2)).1 y) = SmashProduct.mk _ _
        ((g • (GIsoCat.sphereFunctor 𝒱).map f.1).1 x)
        ((g • (GIsoCat.sphereFunctor 𝒱).map f.2).1 y)
    rw [(GIsoCat.sphereFunctor 𝒱).map_smul, (GIsoCat.sphereFunctor 𝒱).map_smul]

variable (𝒱) in
def sphereExternalSmash :
    IGSpace.ExternalSmash (GIsoCat.sphereFunctor 𝒱) (GIsoCat.sphereFunctor 𝒱) where
  toBiSpace := sphereSmashBi 𝒱
  e _ _ := Homeomorph.refl _
  e_pt _ _ := rfl
  e_act _ _ _ _ _ := rfl
  e_map _ _ _ _ := rfl

end External

section ExternalFunction

variable {G : Type} [Group G] [TopologicalSpace G] {𝒱 : Set (GInnerProductSpace.{0, 0} G)}

theorem giso_smul_id (g : G) (V : GIsoCat 𝒱) : g • 𝟙 V = 𝟙 V :=
  LinearIsometryEquiv.ext fun x => show (V.obj.act g * V.obj.act g⁻¹) x = x by
    rw [← map_mul, mul_inv_cancel, map_one]; rfl

theorem act_map_eq {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    [∀ X Y : C, MulAction G (X ⟶ Y)] (F : ContinuousGFunctor G C (Arrows G)) {X X' : C}
    (f : X ⟶ X') (g : G) (x : (F.obj X).obj.right.obj.V) :
    act (F.obj X').obj g ((F.map f).1 x) = (F.map (g • f)).1 (act (F.obj X).obj g x) := by
  rw [F.map_smul]
  change _ = act (F.obj X').obj g ((F.map f).1 (act (F.obj X).obj g⁻¹ (act (F.obj X).obj g x)))
  rw [← bact_mul, inv_mul_cancel, bact_one]

theorem continuous_arrows_smul (X X' : Arrows G) (g : G) :
    Continuous fun h : X ⟶ X' => g • h :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp _).comp
    ((ContinuousMap.continuous_precomp _).comp continuous_subtype_val)) _

theorem continuous_sphereSmashBi_left [DiscreteTopology G] (V V' W : GIsoCat 𝒱) :
    Continuous fun p : (V ⟶ V') × ((sphereSmashBi 𝒱).obj (V, W)).obj.right.obj.V =>
      ((sphereSmashBi 𝒱).map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2 := by
  have hev : Continuous fun q : (V ⟶ V') × OnePoint V.obj =>
      ((GIsoCat.sphereFunctor 𝒱).map q.1).1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp
      (((GIsoCat.sphereFunctor 𝒱).continuous_map V V').comp continuous_fst)).prodMk
        continuous_snd)
  refine isQuotientMap_quot_mk.continuous_lift_prod_right ?_
  exact continuous_quot_mk.comp ((hev.comp (continuous_fst.prodMk
    (continuous_fst.comp continuous_snd))).prodMk
      (((GIsoCat.sphereFunctor 𝒱).map (𝟙 W)).1.continuous.comp
        (continuous_snd.comp continuous_snd)))

variable (Y : IGSpace G 𝒱) (Z : IGBiSpace G 𝒱)

def sliceMap {V V' : GIsoCat 𝒱} (f : V ⟶ V') : Z.slice V ⟶ Z.slice V' where
  app W := Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)
  naturality W W' f' := by
    change Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f') ≫ Z.map (X := (V, W')) (Y := (V', W'))
      (f, 𝟙 W') = Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W) ≫
        Z.map (X := (V', W)) (Y := (V', W')) (𝟙 V', f')
    rw [← Z.map_comp, ← Z.map_comp]
    congr 1

def natSmul (V : GIsoCat 𝒱) (g : G) (α : Y.toFunctor ⟶ Z.slice V) :
    Y.toFunctor ⟶ Z.slice V where
  app W := g • α.app W
  naturality W W' f := Arrows.hom_ext fun y => by
    have hα := congrArg (fun φ => Arrows.Hom.toContinuousMap φ (act (Y.obj W).obj g⁻¹ y))
      (α.naturality (g⁻¹ • f))
    have h4 : g • ((𝟙 V, g⁻¹ • f) : (V ⟶ V) × (W ⟶ W')) = (𝟙 V, f) :=
      Prod.ext (show g • 𝟙 V = 𝟙 V from giso_smul_id g V)
        (show g • g⁻¹ • f = f from smul_inv_smul g f)
    change act (Z.obj (V, W')).obj g ((α.app W').1 (act (Y.obj W').obj g⁻¹ ((Y.map f).1 y))) =
      (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f)).1
        (act (Z.obj (V, W)).obj g ((α.app W).1 (act (Y.obj W).obj g⁻¹ y)))
    change (α.app W').1 ((Y.map (g⁻¹ • f)).1 _) =
      (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, g⁻¹ • f)).1 ((α.app W).1 _) at hα
    rw [act_map_eq Y f g⁻¹ y, hα, act_map_eq Z (X := (V, W)) (X' := (V, W')) (𝟙 V, g⁻¹ • f) g]
    exact congrArg (fun q => (Z.map (X := (V, W)) (Y := (V, W')) q).1 _) h4

def natPt (V : GIsoCat 𝒱) : Y.toFunctor ⟶ Z.slice V where
  app W := ⟨ContinuousMap.const _ (pt (Z.obj (V, W)).obj), rfl⟩
  naturality W W' f := Arrows.hom_ext fun _ =>
    (Z.map (X := (V, W)) (Y := (V, W')) (𝟙 V, f)).2.symm

theorem natSmul_one (V : GIsoCat 𝒱) (α : Y.toFunctor ⟶ Z.slice V) : natSmul Y Z V 1 α = α :=
  NatTrans.ext (funext fun W => one_smul G (α.app W))

theorem natSmul_mul (V : GIsoCat 𝒱) (g h : G) (α : Y.toFunctor ⟶ Z.slice V) :
    natSmul Y Z V (g * h) α = natSmul Y Z V g (natSmul Y Z V h α) :=
  NatTrans.ext (funext fun W => mul_smul g h (α.app W))

theorem natSmul_pt (V : GIsoCat 𝒱) (g : G) : natSmul Y Z V g (natPt Y Z V) = natPt Y Z V :=
  NatTrans.ext (funext fun _ => Arrows.hom_ext fun _ => bact_pt _ g)

theorem continuous_natSmul (V : GIsoCat 𝒱) (g : G) : Continuous (natSmul Y Z V g) :=
  continuous_induced_rng.2 (continuous_pi fun W => (continuous_arrows_smul _ _ g).comp
    ((continuous_apply W).comp continuous_induced_dom))

def natPost {V V' : GIsoCat 𝒱} (f : V ⟶ V') (α : Y.toFunctor ⟶ Z.slice V) :
    Y.toFunctor ⟶ Z.slice V' :=
  α ≫ sliceMap Z f

theorem natPost_pt {V V' : GIsoCat 𝒱} (f : V ⟶ V') :
    natPost Y Z f (natPt Y Z V) = natPt Y Z V' :=
  NatTrans.ext (funext fun W => Arrows.hom_ext fun _ => (Z.map (X := (V, W)) (Y := (V', W))
    (f, 𝟙 W)).2)

theorem natPost_id (V : GIsoCat 𝒱) (α : Y.toFunctor ⟶ Z.slice V) : natPost Y Z (𝟙 V) α = α :=
  NatTrans.ext (funext fun W => by
    change α.app W ≫ Z.map (𝟙 (V, W)) = α.app W
    erw [CategoryTheory.Functor.map_id]
    exact Category.comp_id _)

theorem natPost_comp {V V' V'' : GIsoCat 𝒱} (f : V ⟶ V') (f' : V' ⟶ V'')
    (α : Y.toFunctor ⟶ Z.slice V) :
    natPost Y Z (f ≫ f') α = natPost Y Z f' (natPost Y Z f α) :=
  NatTrans.ext (funext fun W => by
    change α.app W ≫ Z.map (X := (V, W)) (Y := (V'', W)) (f ≫ f', 𝟙 W) =
      (α.app W ≫ Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)) ≫
        Z.map (X := (V', W)) (Y := (V'', W)) (f', 𝟙 W)
    rw [Category.assoc, ← Z.map_comp]
    congr 2)

theorem natPost_smul {V V' : GIsoCat 𝒱} (f : V ⟶ V') (g : G) (α : Y.toFunctor ⟶ Z.slice V) :
    natPost Y Z (g • f) α = natSmul Y Z V' g (natPost Y Z f (natSmul Y Z V g⁻¹ α)) :=
  NatTrans.ext (funext fun W => Arrows.hom_ext fun y => by
    have h4 : g • ((f, 𝟙 W) : (V ⟶ V') × (W ⟶ W)) = (g • f, 𝟙 W) :=
      Prod.ext rfl (show g • 𝟙 W = 𝟙 W from giso_smul_id g W)
    change (Z.map (X := (V, W)) (Y := (V', W)) (g • f, 𝟙 W)).1 ((α.app W).1 y) =
      act (Z.obj (V', W)).obj g ((Z.map (X := (V, W)) (Y := (V', W)) (f, 𝟙 W)).1
        (act (Z.obj (V, W)).obj g⁻¹ ((α.app W).1 (act (Y.obj W).obj g⁻¹⁻¹
          (act (Y.obj W).obj g⁻¹ y)))))
    rw [← bact_mul, inv_inv, mul_inv_cancel, bact_one,
      act_map_eq Z (X := (V, W)) (X' := (V', W)) (f, 𝟙 W) g, ← bact_mul, mul_inv_cancel,
      bact_one]
    exact congrArg (fun q => (Z.map (X := (V, W)) (Y := (V', W)) q).1 _) h4.symm)

variable [∀ W, LocallyCompactSpace (Y.obj W).obj.right.obj.V]

theorem continuous_natPost (hZ : ∀ V V' W, Continuous fun p : (V ⟶ V') ×
      (Z.obj (V, W)).obj.right.obj.V => (Z.map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2)
    (V V' : GIsoCat 𝒱) :
    Continuous fun p : (V ⟶ V') × (Y.toFunctor ⟶ Z.slice V) => natPost Y Z p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun W => ?_)
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  have hα : Continuous fun q : ((V ⟶ V') × (Y.toFunctor ⟶ Z.slice V)) ×
      (Y.obj W).obj.right.obj.V => (q.1.2.app W).1 q.2 :=
    continuous_eval.comp ((continuous_subtype_val.comp ((continuous_apply W).comp
      (continuous_induced_dom.comp (continuous_snd.comp continuous_fst)))).prodMk continuous_snd)
  exact (hZ V V' W).comp ((continuous_fst.comp continuous_fst).prodMk hα)

variable [∀ V, Small.{0} (Y.toFunctor ⟶ Z.slice V)]

variable (hZ : ∀ V V' W, Continuous fun p : (V ⟶ V') × (Z.obj (V, W)).obj.right.obj.V =>
  (Z.map (X := (V, W)) (Y := (V', W)) (p.1, 𝟙 W)).1 p.2)

def extFunMap {V V' : GIsoCat 𝒱} (f : V ⟶ V') :
    C(Shrink.{0} (Y.toFunctor ⟶ Z.slice V), Shrink.{0} (Y.toFunctor ⟶ Z.slice V')) :=
  ⟨fun s => equivShrink _ (natPost Y Z f ((equivShrink _).symm s)),
    (Shrink.homeomorph _).continuous.comp ((continuous_natPost Y Z hZ V V').comp
      (continuous_const.prodMk (Shrink.homeomorph _).symm.continuous))⟩

theorem extFunMap_pt {V V' : GIsoCat 𝒱} (f : V ⟶ V') :
    extFunMap Y Z hZ f (equivShrink _ (natPt Y Z V)) = equivShrink _ (natPt Y Z V') := by
  change equivShrink _ (natPost Y Z f ((equivShrink _).symm (equivShrink _ (natPt Y Z V)))) = _
  rw [Equiv.symm_apply_apply, natPost_pt]

theorem extFunMap_id (V : GIsoCat 𝒱) (s : Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) :
    extFunMap Y Z hZ (𝟙 V) s = s := by
  change equivShrink _ (natPost Y Z (𝟙 V) ((equivShrink _).symm s)) = s
  rw [natPost_id, Equiv.apply_symm_apply]

theorem extFunMap_comp {V V' V'' : GIsoCat 𝒱} (f : V ⟶ V') (f' : V' ⟶ V'')
    (s : Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) :
    extFunMap Y Z hZ (f ≫ f') s = extFunMap Y Z hZ f' (extFunMap Y Z hZ f s) := by
  change equivShrink _ (natPost Y Z (f ≫ f') ((equivShrink _).symm s)) =
    equivShrink _ (natPost Y Z f' ((equivShrink _).symm
      (equivShrink _ (natPost Y Z f ((equivShrink _).symm s)))))
  rw [Equiv.symm_apply_apply, natPost_comp]

theorem continuous_extFunMap (V V' : GIsoCat 𝒱) :
    Continuous fun f : V ⟶ V' => extFunMap Y Z hZ f :=
  ContinuousMap.continuous_of_continuous_uncurry _
    ((Shrink.homeomorph _).continuous.comp ((continuous_natPost Y Z hZ V V').comp
      (continuous_fst.prodMk ((Shrink.homeomorph _).symm.continuous.comp continuous_snd))))

variable [DiscreteTopology G]

def extFunBased (V : GIsoCat 𝒱) : Based G :=
  ofAct (Shrink.{0} (Y.toFunctor ⟶ Z.slice V)) (equivShrink _ (natPt Y Z V))
    (fun g s => equivShrink _ (natSmul Y Z V g ((equivShrink _).symm s)))
    (continuous_prod_of_discrete_left.2 fun g => (Shrink.homeomorph _).continuous.comp
      ((continuous_natSmul Y Z V g).comp (Shrink.homeomorph _).symm.continuous))
    (fun s => by simp only [natSmul_one, Equiv.apply_symm_apply])
    (fun g h s => by simp only [Equiv.symm_apply_apply, natSmul_mul])
    (fun g => by simp only [Equiv.symm_apply_apply, natSmul_pt])

def extFunIG : IGSpace G 𝒱 where
  obj V := ⟨extFunBased Y Z V⟩
  map {V V'} f := ⟨extFunMap Y Z hZ f, extFunMap_pt Y Z hZ f⟩
  map_id V := Arrows.hom_ext fun s => extFunMap_id Y Z hZ V s
  map_comp f f' := Arrows.hom_ext fun s => extFunMap_comp Y Z hZ f f' s
  continuous_map V V' := (continuous_extFunMap Y Z hZ V V').subtype_mk _
  map_smul {V V'} g f := Arrows.hom_ext fun s => by
    change equivShrink _ (natPost Y Z (g • f) ((equivShrink _).symm s)) =
      equivShrink _ (natSmul Y Z V' g ((equivShrink _).symm (equivShrink _ (natPost Y Z f
        ((equivShrink _).symm (equivShrink _ (natSmul Y Z V g⁻¹ ((equivShrink _).symm s))))))))
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, natPost_smul]

def extFunctionObj : IGSpace.ExternalFunction Y Z where
  toIGSpace := extFunIG Y Z hZ
  e V := (Shrink.homeomorph _).symm
  e_pt V W := by
    change (((equivShrink _).symm (equivShrink _ (natPt Y Z V))).app W).1 = _
    rw [Equiv.symm_apply_apply]
    rfl
  e_act V g x W := by
    change ((equivShrink _).symm (equivShrink _ (natSmul Y Z V g ((equivShrink _).symm x)))).app W
      = _
    rw [Equiv.symm_apply_apply]
    rfl
  e_map {V V'} f x W := by
    change ((equivShrink _).symm (equivShrink _ (natPost Y Z f ((equivShrink _).symm x)))).app W
      = _
    rw [Equiv.symm_apply_apply]
    rfl

end ExternalFunction

def signSmashSign : IGSpace.ExternalSmash signSphere signSphere :=
  sphereExternalSmash _

def signObj : GIsoCat ({signLine} : Set (GInnerProductSpace.{0, 0} (Multiplicative ℤ))) :=
  ⟨signLine, rfl⟩

theorem signSmashSign_act (x y : OnePoint signLine) :
    act (signSmashSign.toBiSpace.obj (signObj, signObj)).obj (Multiplicative.ofAdd 1)
        (SmashProduct.mk _ _ x y) =
      SmashProduct.mk (∞ : OnePoint signLine) (∞ : OnePoint signLine)
        (OnePoint.map (signLine.act (Multiplicative.ofAdd 1)) x)
        (OnePoint.map (signLine.act (Multiplicative.ofAdd 1)) y) :=
  rfl

instance small_natTrans_sign (Y : IGSpace (Multiplicative ℤ) ({signLine} : Set _))
    (Z : IGBiSpace (Multiplicative ℤ) ({signLine} : Set _)) (V : GIsoCat ({signLine} : Set _)) :
    Small.{0} (Y.toFunctor ⟶ Z.slice V) :=
  small_of_injective (f := fun α : Y.toFunctor ⟶ Z.slice V => α.app signObj) fun α β h =>
    NatTrans.ext (funext fun W => by
      obtain ⟨W, hW⟩ := W
      rw [Set.mem_singleton_iff] at hW
      subst hW
      exact h)

def signFunctionSign :
    IGSpace.ExternalFunction signSphere (sphereSmashBi ({signLine} : Set _)) :=
  extFunctionObj _ _ continuous_sphereSmashBi_left

theorem signLine_act_ofAdd_one :
    signLine.act (Multiplicative.ofAdd 1) (1 : ℝ) = (-1 : ℝ) := by
  change (zpowersHom _ (LinearIsometryEquiv.neg ℝ) (Multiplicative.ofAdd 1)) (1 : ℝ) = (-1 : ℝ)
  rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  rfl

theorem not_compactSpace : ¬ CompactSpace (Multiplicative ℤ) := by
  intro h
  have : Finite (Multiplicative ℤ) := finite_of_compact_of_discrete
  have : Infinite (Multiplicative ℤ) :=
    Infinite.of_injective Multiplicative.ofAdd Multiplicative.ofAdd.injective
  exact not_finite (Multiplicative ℤ)

end ExternalSmashWidening
