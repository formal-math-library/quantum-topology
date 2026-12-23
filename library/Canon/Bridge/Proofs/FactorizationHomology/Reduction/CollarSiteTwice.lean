/-
Acting twice beside a surface compared with attaching two discs at a site.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Endgame.LiftedCompare
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.CollarSite
import Canon.Lemmas.PrOperad.Reading.Tetrahedron

/-!
# Acting twice compared with a site of attachment

When morphisms carry two planes to the two discs and to the surface beside two discs of a site,
acting twice on a system of families is attaching twice at the site: its isomorphism with acting
by the product is the associativity followed by the product of labels, and its loops are the loop
of the site, as soon as the two paths are homotopic.

* `FactorizationHomology.Bridge.SiteMorphisms.Twice`: the morphisms of two planes.
* `SiteMorphisms.Twice.mulIso`: the product of labels at the site.
* `SiteMorphisms.Twice.carry_tensorAt`, `carry_loopAt`: the product and the loop.
-/

universe vA uA w vM uM uY uS vC' uC'

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve
  FactorizationHomology.Disk2Op
open Canon (DiscConfiguration swapFirst)

noncomputable section

namespace FactorizationHomology.Bridge

open DiskFunctor DiskFunctor.Elements

variable {hC : ContinuousComp (OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false))}
  {P : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) →
    Prop}
  {C' : Type uC'} [Category.{vC'} C'] [∀ X Y : C', TopologicalSpace (X ⟶ Y)]
  {hC' : ContinuousComp C'} {P' : C' → Prop} {G : DiskFunctor.{w, w + 1} hC' P'}
  {Ψ : OperadicNerve.Fam (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false) ⥤
    C'}
  {hΨ : ∀ X Y, Continuous fun f : X ⟶ Y => Ψ.map f} {hP : ∀ X, P X → P' (Ψ.obj X)}
  {A : Type uA} [Category.{vA} A] [MonoidalCategory A]
  {K : PlaneCoordinates (G.comap (hC := hC) Ψ hΨ hP) A} {O : PlaneMultiplication K}
  {X₀ Xd : {D : OperadicNerve.Fam (Surface.forget.{w + 1} false)
    (Surface.continuous_comp.{w + 1} false) // P D}}
  {M : Type uM} [Category.{vM} M] {e : M ≌ (G.comap (hC := hC) Ψ hΨ hP).obj X₀} {Φ : A ⥤ M ⥤ M}
  {E : DiscElements K e Φ Xd}
  {R : RoundModel.{w + 1, w + 1 + 1, uY} (configModel K.mem) X₀.1}
  {M' : Type uS} [TopologicalSpace M'] {o : Canon.SurfaceOrientation M'}
  {φ : DiscSystem.Map R.system (DiscSystem.disc o)} {J : Canon.DiscJoining o o}
  {L : DiscSystem.JoinLift φ J}
  {D : G.DiscOperations} {S : AttachSite D}

namespace SiteMorphisms

variable (T : SiteMorphisms E S)

omit [MonoidalCategory A] in
/-- A comparison along a path, carried. -/
theorem carry_pathCompare {W : (G.comap (hC := hC) Ψ hΨ hP).Elements} {p q : M}
    {n : W ⟶ PlaneMultiplication.surfacePt e p} {n' : W ⟶ PlaneMultiplication.surfacePt e q}
    [IsIso (Hom.fibre n)] [IsIso (Hom.fibre n')]
    (γ : Path (X := W.base.1 ⟶ X₀.1) (Hom.base n) (Hom.base n')) (h : p ⟶ q)
    (hh : e.functor.map h = (pathCompare n n' γ).hom) {x y : G.obj S.base}
    {m : comapElement W ⟶ ⟨S.base, x⟩} {m' : comapElement W ⟶ ⟨S.base, y⟩} [IsIso (Hom.fibre m)]
    [IsIso (Hom.fibre m')] {f : T.carry.obj p ⟶ x} {g : T.carry.obj q ⟶ y}
    (hf : (comapHom n ≫ T.carryHom p) ≫ Elements.lift f = m)
    (hg : (comapHom n' ≫ T.carryHom q) ≫ Elements.lift g = m')
    (δ : Path (X := Ψ.obj W.base.1 ⟶ S.base.1) (Hom.base m) (Hom.base m'))
    (hδ : ∀ t, δ t = Ψ.map (γ t) ≫ T.base) :
    T.carry.map h ≫ g = f ≫ (pathCompare m m' δ).hom := by
  have e₁ : T.carry.map h =
      (pathCompare (comapHom n ≫ T.carryHom p) (comapHom n' ≫ T.carryHom q)
        (pathPostcomp hC' (γ.map (hΨ _ _)) T.base rfl rfl)).hom := by
    refine (congrArg (G.app (X := comapObj Ψ hP X₀) (Y := S.base) T.base).map
      (hh.trans (pathCompare_comap n n' γ))).trans ?_
    exact (pathCompare_postHom (X := comapObj Ψ hP X₀) (Y := S.base) (n := comapHom n)
      (n' := comapHom n') (γ.map (hΨ _ _)) T.base
      (pathPostcomp hC' (γ.map (hΨ _ _)) T.base rfl rfl)
      fun t => pathPostcomp_apply hC' _ _ _ _ t).symm
  rw [e₁]
  exact pathCompare_natural (𝟙 (comapElement W)) _ δ (hf.trans (Category.id_comp _).symm)
    (hg.trans (Category.id_comp _).symm) fun t =>
      (pathPostcomp_apply hC' _ _ _ _ t).trans ((hδ t).symm.trans (Category.id_comp _).symm)

variable (B : E.Beside R L.join) (y₀ : R.system.Y 0)

/-- Two planes carried to the two discs, alone and beside the surface. -/
structure Twice where
  /-- The two discs. -/
  two : Ψ.obj (planes.{w + 1} 2) ⟶ D.two.1
  two_fst : two ≫ D.pair.fst = Ψ.map (planeProj 0) ≫ T.disc
  two_snd : two ≫ D.pair.snd = Ψ.map (planeProj 1) ≫ T.disc
  /-- The surface beside two discs. -/
  twice : Ψ.obj (planes.{w + 1} 2) ⟶ S.withTwo.1
  twice_fst : twice ≫ S.twice.fst =
    Ψ.map (pick (fun _ : Fin 1 => (0 : Fin 2)) ≫ B.beside 0 y₀) ≫ T.withDisc
  twice_snd : twice ≫ S.twice.snd = Ψ.map (planeProj 1) ≫ T.disc

namespace Twice

variable {T B y₀} (H : Twice T B y₀) (a b : A)

/-- The two labels. -/
abbrev labelPairOf : Fin 2 → A :=
  Fin.cons a (Fin.cons b Fin.elim0)

/-- Two labels at the two discs. -/
def labelsHom : comapElement (K.pt 2 (labelPairOf a b)) ⟶
    D.pair.pt (T.labels.obj a) (T.labels.obj b) :=
  D.pair.toPair _ _ (comapHom (K.πTo (labelPairOf a b) (0 : Fin 2)
      (Fin.cons_zero (α := fun _ => A) a _)) ≫ T.labelHom a)
    (comapHom (K.πTo (labelPairOf a b) (1 : Fin 2)
      (DiscElements.Beside.cons_cons_one a b)) ≫ T.labelHom b) H.two
    (H.two_fst.trans (congrArg (fun f => Ψ.map f ≫ T.disc) (K.πTo_base _ _ _).symm))
    (H.two_snd.trans (congrArg (fun f => Ψ.map f ≫ T.disc) (K.πTo_base _ _ _).symm))

instance isIso_labelsHom : IsIso (Hom.fibre (H.labelsHom a b)) :=
  D.pair.isIso_toPair _ _ _ _ _ _ _

/-- The product of two labels, carried. -/
def mulHom : comapElement (K.pt 2 (labelPairOf a b)) ⟶ ⟨D.disc, T.labels.obj (a ⊗ b)⟩ :=
  comapHom (O.mulTo (labelPairOf a b) (a := a ⊗ b) rfl) ≫ T.labelHom (a ⊗ b)

instance isIso_mulHom : IsIso (Hom.fibre (mulHom (O := O) (T := T) a b)) := by
  have := O.isIso_mulTo (labelPairOf a b) (a := a ⊗ b) rfl
  unfold mulHom
  infer_instance

variable (μ : Path (H.two ≫ D.mulMap) (Ψ.map (configHom (DiscConfiguration.pair 0)) ≫ T.disc))

/-- The product of labels at the site. -/
def mulIso : (D.mul.obj (T.labels.obj a)).obj (T.labels.obj b) ≅ T.labels.obj (a ⊗ b) :=
  pathCompare (H.labelsHom a b ≫ D.toMul _ _) (mulHom (O := O) (T := T) a b)
    (μ.cast rfl (congrArg (fun f => Ψ.map f ≫ T.disc) (O.mulTo_base _ _)))

/-- The first label beside the surface. -/
def firstPart : comapElement (K.pt 2 (labelPairOf a b)) ⟶
    S.pair.pt (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (T.labels.obj a) :=
  comapHom (K.sel (fun _ : Fin 1 => (0 : Fin 2)) (Function.injective_of_subsingleton _)
    (labelPairOf a b) (Fin.cons a Fin.elim0) (Fin.cases rfl fun i => i.elim0) ≫
      B.extend O y₀ a Fin.elim0 (𝟙 _)) ≫ T.pairHom _ a

instance isIso_firstPart :
    IsIso (Hom.fibre (firstPart (O := O) (T := T) (B := B) (y₀ := y₀) a b)) := by
  have : IsIso (Hom.fibre
      (B.extend O y₀ a Fin.elim0 (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0)))) := by
    have := TwiceData.isIso_toSurface_id (O := O) (e := e) (R := R) y₀ (Fin.elim0 : Fin 0 → A)
    exact IsPairing.isIso_pair ..
  unfold firstPart
  infer_instance

/-- Two labels beside the surface. -/
def twiceHom : comapElement (K.pt 2 (labelPairOf a b)) ⟶
    S.twicePt (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (T.labels.obj a)
      (T.labels.obj b) :=
  S.twice.toPair _ _ (firstPart (O := O) (T := T) (B := B) (y₀ := y₀) a b)
    (comapHom (K.πTo (labelPairOf a b) (1 : Fin 2) (DiscElements.Beside.cons_cons_one a b)) ≫
      T.labelHom b) H.twice
    (H.twice_fst.trans (congrArg (fun f => Ψ.map f ≫ T.withDisc)
      (congrArg (pick _ ≫ ·) (B.extend_base O y₀ a Fin.elim0 (𝟙 _)).symm)))
    (H.twice_snd.trans (congrArg (fun f => Ψ.map f ≫ T.disc) (K.πTo_base _ _ _).symm))

instance isIso_twiceHom : IsIso (Hom.fibre (H.twiceHom (O := O) a b)) :=
  S.twice.isIso_toPair _ _ _ _ _ _ _

@[reassoc]
theorem twiceHom_initPart :
    H.twiceHom a b ≫ S.initPart _ _ _ = firstPart (O := O) (T := T) (B := B) (y₀ := y₀) a b :=
  S.twice.toPair_proj₁ _ _ _ _ _ _ _

@[reassoc]
theorem twiceHom_proj₂ :
    H.twiceHom (O := O) a b ≫ S.twice.proj₂ _ _ =
      comapHom (K.πTo (labelPairOf a b) (1 : Fin 2) (DiscElements.Beside.cons_cons_one a b)) ≫
        T.labelHom b :=
  S.twice.toPair_proj₂ _ _ _ _ _ _ _

/-- Two labels beside the surface, alone, are the two labels. -/
@[reassoc]
theorem twiceHom_discsMor :
    H.twiceHom (O := O) a b ≫ S.discsMor _ _ _ = H.labelsHom a b := by
  refine (D.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, AttachSite.discsMor_proj₁, twiceHom_initPart_assoc, firstPart,
      Category.assoc, SiteMorphisms.pairHom_proj₂, ← comapHom_comp_assoc, Category.assoc,
      DiscElements.Beside.extend_snd, K.sel_πTo]
    exact (D.pair.toPair_proj₁ _ _ _ _ _ _ _).symm
  · rw [Category.assoc, AttachSite.discsMor_proj₂, twiceHom_proj₂]
    exact (D.pair.toPair_proj₂ _ _ _ _ _ _ _).symm

/-- A map of an attached object is a map of pairs. -/
theorem toAct_lift {x x' : G.obj S.base} (f : x ⟶ x') (c : G.obj D.disc) :
    S.toAct x c ≫ Elements.lift ((S.act.obj c).map f) =
      S.pair.liftMap f (𝟙 c) ≫ S.toAct x' c := by
  refine ((S.pair.liftMap_toAlong S.attach f (𝟙 c)).trans
    (congrArg (fun q => S.toAct x c ≫ Elements.lift q) ?_)).symm
  rw [Pairing.map_value_eq, CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- Extending twice, carried, is the first disc attached beside the second. -/
theorem pushed_carry :
    (comapHom (B.pushed O y₀ a b) ≫ T.pairHom _ b) ≫
        S.pair.liftMap (T.actIso ((O.surfaceValue e R).obj y₀ Fin.elim0) a).hom
          (𝟙 (T.labels.obj b)) =
      H.twiceHom a b ≫ S.firstMor _ _ _ := by
  refine (S.pair.isPairing _ _).hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₁,
      SiteMorphisms.pairHom_proj₁_assoc, ← comapHom_comp_assoc, DiscElements.Beside.pushed_fst,
      Category.assoc, AttachSite.firstMor_proj₁, twiceHom_initPart_assoc, firstPart,
      Category.assoc, ← SiteMorphisms.attach_carry]
    have h := B.toSurface_comparisonAt_inv O y₀ a Fin.elim0
      (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0))
    rw [CategoryTheory.Functor.map_id, Category.comp_id] at h
    rw [h, ← Category.assoc (K.sel _ _ _ _ _), comapHom_comp]
    simp only [Category.assoc]
  · rw [Category.assoc, Category.assoc, Pairing.liftMap_proj₂,
      SiteMorphisms.pairHom_proj₂_assoc, ← comapHom_comp_assoc, DiscElements.Beside.pushed_snd,
      lift_id, Category.assoc, AttachSite.firstMor_proj₂, twiceHom_proj₂]
    exact congrArg (comapHom _ ≫ ·) (Category.comp_id _)

/-- Acting twice, carried. -/
abbrev twiceIso :
    T.carry.obj ((Φ.obj b).obj ((Φ.obj a).obj ((O.surfaceValue e R).obj y₀ Fin.elim0))) ≅
    (S.act.obj (T.labels.obj b)).obj
      ((S.act.obj (T.labels.obj a)).obj (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0))) :=
  T.actIso _ b ≪≫ (S.act.obj (T.labels.obj b)).mapIso
    (T.actIso ((O.surfaceValue e R).obj y₀ Fin.elim0) a)

/-- Acting twice, carried, in elements. -/
theorem twiceAttached_carry :
    (comapHom (B.twiceAttached (O := O) y₀ a b) ≫ T.carryHom _) ≫
        Elements.lift (twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom =
      H.twiceHom a b ≫ S.firstMor _ _ _ ≫ S.toAct _ _ := by
  rw [DiscElements.Beside.twiceAttached, comapHom_comp, Iso.trans_hom, ← lift_comp_lift,
    Category.assoc (comapHom (B.pushed O y₀ a b)), ← Category.assoc _ (Elements.lift _),
    Category.assoc (comapHom (B.pushed O y₀ a b)) (_ ≫ _), T.attach_carry, Category.assoc,
    Category.assoc, Functor.mapIso_hom, toAct_lift]
  exact ((congrArg (comapHom (B.pushed O y₀ a b) ≫ ·) (Category.assoc _ _ _).symm).trans
    (Category.assoc _ _ _).symm).trans
      (((congrArg (· ≫ S.toAct _ _) ((Category.assoc _ _ _).symm.trans (H.pushed_carry a b))).trans
        (Category.assoc _ _ _)))

/-- The product extended beside the surface, carried. -/
def fusedHom : comapElement (K.pt 2 (labelPairOf a b)) ⟶
    S.pair.pt (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (T.labels.obj (a ⊗ b)) :=
  comapHom (O.fuseHom (labelPairOf a b) ≫
    B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0))) ≫ T.pairHom _ _

instance isIso_fusedHom :
    IsIso (Hom.fibre (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b)) := by
  have h₁ : IsIso (Hom.fibre (O.fuseHom (labelPairOf a b))) := O.isIso_fuseHom _
  have h₂ : IsIso (Hom.fibre
      (B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0)))) := by
    have := TwiceData.isIso_toSurface_id (O := O) (e := e) (R := R) y₀ (Fin.elim0 : Fin 0 → A)
    exact IsPairing.isIso_pair ..
  have : IsIso (Hom.fibre (O.fuseHom (labelPairOf a b) ≫
      B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0)))) :=
    @isIso_fibre_comp' _ _ _ _ _ _ _ _ _ _ _ h₁ h₂
  unfold fusedHom
  infer_instance

omit [MonoidalCategory A] in
/-- Morphisms of labels at no discs are equal. -/
theorem toNoLabels_ext {W : (G.comap (hC := hC) Ψ hΨ hP).Elements} {X : Fin 0 → A}
    (g g' : W ⟶ K.pt 0 X) : g = g' :=
  K.hom_ext fun i => i.elim0

/-- Fusing, then extending, has the product as second part. -/
theorem fuseHom_extend_snd :
    (O.fuseHom (labelPairOf a b) ≫
        B.extend O y₀ (a ⊗ b) Fin.elim0 (𝟙 ((O.surfaceValue e R).obj y₀ Fin.elim0))) ≫
      E.snd _ (a ⊗ b) = O.mulTo (labelPairOf a b) rfl := by
  refine (Category.assoc _ _ _).trans ((congrArg (O.fuseHom _ ≫ ·)
    (B.extend_snd O y₀ (a ⊗ b) Fin.elim0 _)).trans ?_)
  refine (O.fuseHom_πTo_zero _ _).trans ((O.sel_mulTo (y := labelPairOf a b)
    (firstTwo_injective 0) _ (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
    rfl).symm.trans ?_)
  refine (congrArg (· ≫ O.mulTo _ rfl) (K.hom_ext_πTo (Fin.cases ?_
    (Fin.cases ?_ fun i => i.elim0)))).trans (Category.id_comp _)
  · rw [K.sel_πTo, Category.id_comp]
    rfl
  · rw [K.sel_πTo, Category.id_comp]
    rfl

/-- The product fused and attached, carried. -/
theorem fusedAttached_carry :
    (comapHom (B.fusedAttached (O := O) y₀ a b) ≫ T.carryHom _) ≫
        Elements.lift (T.actIso ((O.surfaceValue e R).obj y₀ Fin.elim0) (a ⊗ b)).hom =
      fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫ S.toAct _ _ := by
  rw [DiscElements.Beside.fusedAttached, comapHom_comp]
  exact (((congrArg (· ≫ Elements.lift _) (Category.assoc _ _ _)).trans
    (Category.assoc _ _ _)).trans (congrArg (_ ≫ ·) (T.attach_carry _ _))).trans
      (Category.assoc _ _ _).symm

theorem fusedHom_base :
    Hom.base (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b) =
      Ψ.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ T.withDisc :=
  congrArg (fun f => Ψ.map (configHom (DiscConfiguration.pair 0) ≫ f) ≫ T.withDisc)
    (B.extend_base O y₀ (a ⊗ b) Fin.elim0 _)

variable (Γ : Path (H.twice ≫ S.product)
    (Ψ.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ T.withDisc))
  (hfst : ∀ t, Γ t ≫ S.pair.fst = H.twice ≫ S.product ≫ S.pair.fst)
  (hsnd : ∀ t, Γ t ≫ S.pair.snd = μ t)

include hfst hsnd in
/-- Two discs multiplied beside the surface compare with the product extended, along the halves,
by the product of labels. -/
theorem pathCompare_product
    (δ : Path (X := Ψ.obj (planes.{w + 1} 2) ⟶ S.base.1)
      (Hom.base ((H.twiceHom (O := O) a b ≫ S.productMor _ _ _) ≫ S.toAct _ _))
      (Hom.base (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫
        S.toAct (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (T.labels.obj (a ⊗ b)))))
    (ht : ∀ t, δ t = Γ t ≫ S.attach) :
    (pathCompare ((H.twiceHom (O := O) a b ≫ S.productMor _ _ _) ≫ S.toAct _ _)
        (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫ S.toAct _ _) δ).hom =
      (S.act.map (H.mulIso (O := O) a b μ).hom).app
        (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) := by
  let x := T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)
  let Γ' : Path (X := Ψ.obj (planes.{w + 1} 2) ⟶ S.withDisc.1)
      (Hom.base (H.twiceHom (O := O) a b ≫ S.productMor _ _ _))
      (Hom.base (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b)) :=
    Γ.cast rfl (fusedHom_base a b)
  refine (congrArg Iso.hom (pathCompare_congr rfl rfl
    (δ := pathPostcomp hC' Γ' S.attach rfl rfl)
    fun t => (ht t).trans (pathPostcomp_apply hC' Γ' S.attach rfl rfl t).symm)).trans ?_
  refine (S.pathCompare_attach Γ' (f := 𝟙 x) (g := (H.mulIso (O := O) a b μ).hom) ?_ ?_).trans
    ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _))
  · rw [lift_id]
    refine ((congrArg (move _ Γ' ≫ ·) (Category.comp_id _)).trans (move_comp _ _ _)).trans
      ((move_eq_self _ _ fun t => ?_).trans ?_)
    · exact (pathPostcomp_apply hC' _ _ _ _ t).trans ((hfst t).trans (Category.assoc _ _ _).symm)
    · rw [Category.assoc, AttachSite.productMor_proj₁, twiceHom_initPart_assoc, firstPart,
        fusedHom, Category.assoc, Category.assoc, SiteMorphisms.pairHom_proj₁,
        SiteMorphisms.pairHom_proj₁,
        ← comapHom_comp_assoc, ← comapHom_comp_assoc, Category.assoc]
      erw [Category.assoc (O.fuseHom _)]
      rw [DiscElements.Beside.extend_fst, ← Category.assoc]
      erw [DiscElements.Beside.extend_fst, ← Category.assoc (O.fuseHom _)]
      exact congrArg (fun g => comapHom (g ≫ O.toSurface _) ≫ _) (toNoLabels_ext _ _)
  · refine (Category.assoc _ _ _).symm.trans ?_
    have h₂ : fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫ S.pair.proj₂ _ _ =
        mulHom (O := O) (T := T) a b := by
      rw [fusedHom, Category.assoc, SiteMorphisms.pairHom_proj₂, ← comapHom_comp_assoc,
        fuseHom_extend_snd]
      rfl
    rw [h₂, ← move_comp_lift_pathCompare (n := H.labelsHom a b ≫ D.toMul _ _)
      (n' := mulHom (O := O) (T := T) a b)
      (μ.cast rfl (congrArg (fun f => Ψ.map f ≫ T.disc) (O.mulTo_base _ _)))]
    refine congrArg (· ≫ Elements.lift (X := D.disc) (H.mulIso (O := O) a b μ).hom)
      ((move_comp _ _ _).trans (move_ext ?_ _ _ fun t => ?_))
    · rw [Category.assoc, AttachSite.productMor_proj₂, twiceHom_discsMor_assoc]
    · exact (pathPostcomp_apply hC' _ _ _ _ t).trans (hsnd t)

include hfst hsnd in
/-- Acting twice on the system along a path is attaching twice at the site and multiplying, when
the path is homotopic to associativity followed by the halves. -/
theorem carry_tensorAt
    (γ : Path (R.system.pre (DiscConfiguration.pair 0) (L.join 0 y₀))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (Δ : Path (H.twice ≫ S.first ≫ S.attach)
      ((Ψ.map (configHom (DiscConfiguration.pair 0) ≫ B.beside 0 y₀) ≫ T.withDisc) ≫ S.attach))
    (hΔ : ∀ t, Δ t = Ψ.map (R.map 2 (γ (unitInterval.symm t))) ≫ T.base)
    (hh : ((pathPrecomp hC' H.twice S.assocPath (h := H.twice ≫ S.first ≫ S.attach)
        (h' := H.twice ≫ S.product ≫ S.attach) rfl rfl).trans
          (pathPostcomp hC' Γ S.attach (h := H.twice ≫ S.product ≫ S.attach)
            (Category.assoc _ _ _) rfl)).Homotopic Δ) :
    T.carry.map ((DiscElements.Beside.liftedIso O B).tensorAt y₀ γ a b).hom ≫
        (T.actIso ((O.surfaceValue e R).obj y₀ Fin.elim0) (a ⊗ b)).hom =
      (twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom ≫
        (S.assoc (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)) (T.labels.obj a)
          (T.labels.obj b)).hom ≫ (S.act.map (H.mulIso (O := O) a b μ).hom).app _ := by
  let x := T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0)
  let Γ₀ : Path (X := planes.{w + 1} 2 ⟶ X₀.1) (Hom.base (B.twiceAttached (O := O) y₀ a b))
      (Hom.base (B.fusedAttached (O := O) y₀ a b)) :=
    (γ.symm.map (R.map 2).continuous).cast
      (congrArg Hom.base (B.toSurface_twiceRest (O := O) y₀ a b)).symm
      (congrArg Hom.base (B.toSurface_fused (O := O) y₀ a b)).symm
  let mid := (H.twiceHom (O := O) a b ≫ S.productMor x _ _) ≫ S.toAct x _
  let δ₁ : Path (X := Ψ.obj (planes.{w + 1} 2) ⟶ S.base.1)
      (Hom.base (H.twiceHom (O := O) a b ≫ S.firstMor x _ _ ≫ S.toAct _ _)) (Hom.base mid) :=
    (pathPrecomp hC' H.twice S.assocPath (h := H.twice ≫ S.first ≫ S.attach)
      (h' := H.twice ≫ S.product ≫ S.attach) rfl rfl).cast rfl (Category.assoc _ _ _)
  let δ₂ : Path (X := Ψ.obj (planes.{w + 1} 2) ⟶ S.base.1) (Hom.base mid)
      (Hom.base (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫ S.toAct x _)) :=
    (pathPostcomp hC' Γ S.attach (h := (H.twice ≫ S.product) ≫ S.attach) rfl rfl).cast rfl
      (congrArg (· ≫ S.attach) (fusedHom_base a b))
  let δ : Path (X := Ψ.obj (planes.{w + 1} 2) ⟶ S.base.1)
      (Hom.base (H.twiceHom (O := O) a b ≫ S.firstMor x _ _ ≫ S.toAct _ _))
      (Hom.base (fusedHom (O := O) (T := T) (B := B) (y₀ := y₀) a b ≫ S.toAct x _)) :=
    Δ.cast rfl (congrArg (· ≫ S.attach) (fusedHom_base a b))
  refine (T.carry_pathCompare Γ₀ _ (B.map_tensorAt y₀ a b γ Γ₀ fun t => rfl)
    (H.twiceAttached_carry a b) (fusedAttached_carry a b) δ hΔ).trans ?_
  refine congrArg ((twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom ≫ ·) ?_
  rw [pathCompare_homotopic (δ := δ₁.trans δ₂) ?h, ← pathCompare_trans]
  case h =>
    refine (homotopic_cast hh rfl (congrArg (· ≫ S.attach) (fusedHom_base a b)) (fun t => ?_)
      fun t => rfl).symm
    refine (Path.trans_apply _ _ _).trans (Eq.trans ?_ (Path.trans_apply _ _ _).symm)
    split_ifs <;> rfl
  congr 1
  · exact S.assoc_hom_eq x _ _ (H.twiceHom (O := O) a b) δ₁ rfl (Category.assoc _ _ _)
      fun t => pathPrecomp_apply hC' H.twice S.assocPath rfl rfl t
  · exact H.pathCompare_product a b μ Γ hfst hsnd δ₂
      fun t => pathPostcomp_apply hC' Γ S.attach rfl rfl t

/-- The loop of acting twice on the system is the loop of the site at the attached disc, when the
loops are homotopic. -/
theorem carry_loopAt
    (δ : Path (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀)))
      (R.system.pre (DiscConfiguration.relabel (swapFirst 0)) (L.join 1 (L.join 0 y₀))))
    (Δ : Path (H.twice ≫ S.first ≫ S.attach) (H.twice ≫ S.first ≫ S.attach))
    (hΔ : ∀ t, Δ t = Ψ.map (R.map 2 (δ t)) ≫ T.base)
    (hh : ((pathPrecomp hC' (H.twice ≫ S.first) S.loopPath (h := H.twice ≫ S.first ≫ S.attach)
        (h' := H.twice ≫ S.first ≫ S.attach) (Category.assoc _ _ _)
          (Category.assoc _ _ _))).Homotopic Δ) :
    T.carry.map ((DiscElements.Beside.liftedIso O B).loopAt y₀ δ a b).hom ≫
        (twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom =
      (twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom ≫
        (S.loop ((S.act.obj (T.labels.obj a)).obj
          (T.carry.obj ((O.surfaceValue e R).obj y₀ Fin.elim0))) (T.labels.obj b)).hom := by
  let Δ₀ : Path (X := planes.{w + 1} 2 ⟶ X₀.1) (Hom.base (B.twiceAttached (O := O) y₀ a b))
      (Hom.base (B.twiceAttached (O := O) y₀ a b)) :=
    (δ.map (R.map 2).continuous).cast
      (congrArg Hom.base (B.toSurface_twiceRest (O := O) y₀ a b)).symm
      (congrArg Hom.base (B.toSurface_twiceRest (O := O) y₀ a b)).symm
  refine (T.carry_pathCompare Δ₀ _ (B.map_loopAt y₀ a b δ Δ₀ fun t => rfl)
    (H.twiceAttached_carry a b) (H.twiceAttached_carry a b) Δ hΔ).trans ?_
  refine congrArg ((twiceIso (O := O) (T := T) (y₀ := y₀) a b).hom ≫ ·) ?_
  refine (congrArg Iso.hom (pathCompare_homotopic hh).symm).trans ?_
  exact congrArg Iso.hom (pathCompare_precomp (H.twiceHom (O := O) a b ≫ S.firstMor _ _ _) _ _
    (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    fun t => pathPrecomp_apply hC' (H.twice ≫ S.first) S.loopPath (Category.assoc _ _ _)
      (Category.assoc _ _ _) t)

end Twice

end SiteMorphisms

end FactorizationHomology.Bridge

end
