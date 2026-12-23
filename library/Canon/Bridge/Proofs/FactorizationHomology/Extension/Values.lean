/-
The extension of a functor on disks to prescribed values.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Choice
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Extend

/-!
# The functors between prescribed values

* `DiskFunctor.IsStrictId`: the functors of the identities are identities.
* `LinearStructure.extensionData`: the functors and isomorphisms of cocones between prescribed
  values, strict on identities.
* `fn_out`, `pathMap_out`, `mapComp_out`: out of the values of the functor on disks they are the
  legs, the action and the comparisons of the cocone; at the cocone of the functors of morphisms
  they are the functor on disks.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor

universe vC uC w

variable {C : Type uC} [Category.{vC} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {hC : ContinuousComp C} {P : C → Prop} {k : Type w} [CommRing k]
  {F : DiskFunctor.{w, w + 1} hC P}

/-- The functors of the identities are identities, by the identity comparisons. -/
structure IsStrictId (F : DiskFunctor.{w, w + 1} hC P) : Prop where
  map_id : ∀ D, (F.map D D).obj ⟨𝟙 D.1⟩ = 𝟭 (F.obj D)
  mapId_eq : ∀ D, F.mapId D = eqToIso (map_id D)

theorem IsStrictId.mapComp_id_app (hF : F.IsStrictId) {X D : {D : C // P D}} (d : X.1 ⟶ D.1)
    (h : X.1 ⟶ D.1) (w : d ≫ 𝟙 D.1 = h) (x : F.obj X)
    (e : ((F.map X D).obj ⟨h⟩).obj x =
      ((F.map D D).obj ⟨𝟙 D.1⟩).obj (((F.map X D).obj ⟨d⟩).obj x)) :
    (F.mapComp d (𝟙 D.1) h w).hom.app x = eqToHom e := by
  obtain rfl : d = h := (Category.comp_id d).symm.trans w
  have h' := F.mapComp_id d x
  rw [hF.mapId_eq, eqToIso.hom, eqToHom_app] at h'
  exact ((eq_comp_inv_of_comp_eq _ h').trans (Category.id_comp _))
where
  eq_comp_inv_of_comp_eq {A : Type (w + 1)} [Category.{w} A] {a b c : A} {u : a ⟶ b}
      {v : a ⟶ c} (e : b = c) (h : u ≫ eqToHom e = v) : u = v ≫ eqToHom e.symm := by
    subst e
    simpa using h

theorem SliceCocone.cell_inv_congr {M : C} {E : Type*} [Category E] (G : F.SliceCocone M E)
    {X D : {D : C // P D}} (d : X.1 ⟶ D.1) {g g' : D.1 ⟶ M} (hg : g = g') {h : X.1 ⟶ M}
    (w : d ≫ g = h) (w' : d ≫ g' = h) (x : F.obj X) :
    (G.cell d g h w).inv.app x = eqToHom (by rw [hg]) ≫ (G.cell d g' h w').inv.app x := by
  subst hg
  simp

theorem SliceCocone.cell_hom_congr {M : C} {E : Type*} [Category E] (G : F.SliceCocone M E)
    {X D : {D : C // P D}} {d : X.1 ⟶ D.1} {g : D.1 ⟶ M} {h h' : X.1 ⟶ M}
    {w : d ≫ g = h} {w' : d ≫ g = h'} (hh : h = h') (x : F.obj X) :
    (G.cell d g h w).hom.app x = eqToHom (by rw [hh]) ≫ (G.cell d g h' w').hom.app x := by
  subst hh
  simp

section Transports

universe v' u' u''

variable {A : Type u'} [Category.{v'} A]

theorem eqToHom_eq_comp_inv {a b c : A} (m : b ≅ c) (p : a = b) (q : a = c) (r : b = c)
    (hm : m.hom = eqToHom r) : eqToHom p = eqToHom q ≫ m.inv := by
  subst p q
  rw [← cancel_mono m.hom, hm, Category.assoc, ← hm, Iso.inv_hom_id, hm]
  simp

theorem inv_eq_comp_eqToHom {a b c : A} (i : a ≅ b) (m : b ≅ c) (p : a = c)
    (h : i.hom = eqToHom p ≫ m.inv) : i.inv = m.hom ≫ eqToHom p.symm := by
  rw [← cancel_epi i.hom, Iso.hom_inv_id, h]
  simp

theorem path_square {a a' b b' P Q : A} (mf : P ≅ a') (mg : Q ≅ b') (p : a = a') (q : b = b')
    {γ : a' ⟶ b'} {M : P ⟶ Q} {fi : a ⟶ P} {gi : Q ⟶ b} (hfi : fi = eqToHom p ≫ mf.inv)
    (hgi : gi = mg.hom ≫ eqToHom q.symm) (key : M ≫ mg.hom = mf.hom ≫ γ) :
    eqToHom p ≫ γ ≫ eqToHom q.symm = fi ≫ M ≫ gi := by
  subst hfi hgi p q
  simp [key]

theorem comp_square {a t P P' Q R R' T : A} {p : a = Q} {K : Q ⟶ T} (r : T = t) (mh : P ≅ Q)
    {mgh : P' ⟶ R} {m' : P ⟶ R} (s : P = P') (s' : P' = P) (q : R = R') {Mf : R ⟶ T}
    {fh : a ⟶ P} {fg : P' ⟶ R'} {fgm : R' ⟶ t} (hfh : fh = eqToHom p ≫ mh.inv)
    (hfg : fg = mgh ≫ eqToHom q) (hfgm : eqToHom q ≫ fgm = Mf ≫ eqToHom r)
    (hm : mgh = eqToHom s' ≫ m') (key : m' ≫ Mf = mh.hom ≫ K) :
    eqToHom p ≫ K ≫ eqToHom r = fh ≫ eqToHom s ≫ fg ≫ fgm := by
  subst hfh hfg hm
  simp only [Category.assoc]
  rw [hfgm, reassoc_of% key]
  simp

theorem eqToHom_comp_map {B : Type u''} [Category.{v'} B] {Φ Ψ : A ⥤ B} (e : Φ = Ψ) {x y z : A}
    {u : x ⟶ y} {v : x ⟶ z} (q : y = z) (hv : v = u ≫ eqToHom q) (e₀ : Ψ.obj x = Φ.obj x)
    (e₁ : Ψ.obj y = Φ.obj z) : eqToHom e₀ ≫ Φ.map v = Ψ.map u ≫ eqToHom e₁ := by
  subst e q hv
  simp

end Transports

/-- The isomorphism of legs of a path of maps to the vertex. -/
def PathCocone.moveIso {M : C} {E : Type*} [Category E] (G : F.PathCocone M E)
    (D : {D : C // P D}) {f g : D.1 ⟶ M} (γ : Path f g) :
    G.cocone.leg D f ≅ G.cocone.leg D g where
  hom := G.action.move D γ
  inv := G.action.move D γ.symm
  hom_inv_id := by
    rw [← G.action.move_trans, G.action.move_congr D ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
      G.action.move_refl]
  inv_hom_id := by
    rw [← G.action.move_trans, G.action.move_congr D ⟨(Path.Homotopy.reflSymmTrans γ).symm⟩,
      G.action.move_refl]

namespace LinearStructure

variable {L : F.LinearStructure k} {Large : C → Prop}
  (hL : ∀ {M N : C}, (M ⟶ N) → Large M → Large N)

/-- An object with a prescribed value. -/
abbrev Index (L : F.LinearStructure k) (Large : C → Prop) :=
  Σ M : C, L.Pick Large M

/-- The factorisation of an identity. -/
def idFactor (i : Index L Large) : Factor i.2.col (i.2.col.precomp (𝟙 i.1)) where
  fn := 𝟭 _
  good := isCocontinuousLinear_id _
  filler := i.2.col.postcompId ≪≫ i.2.col.precompId.symm

open Classical in
/-- The factorisation of a morphism: the identity for an identity, else the prescribed one. -/
def step {i j : Index L Large} (f : i.1 ⟶ j.1) : Factor i.2.col (j.2.col.precomp f) :=
  if h : ∃ e : i = j, f = eqToHom (congrArg Sigma.fst e) then
    cast (cast_eq h) (idFactor i)
  else i.2.out j.2.value (j.2.col.precomp f) (fun X d => j.2.isLinearLeg X (d ≫ f))
    fun hi => j.2.isZeroCat (hL f hi)
where
  cast_eq {i j : Index L Large} {f : i.1 ⟶ j.1}
      (h : ∃ e : i = j, f = eqToHom (congrArg Sigma.fst e)) :
      Factor i.2.col (i.2.col.precomp (𝟙 i.1)) = Factor i.2.col (j.2.col.precomp f) := by
    obtain ⟨rfl, rfl⟩ := h
    rfl

theorem step_id (i : Index L Large) : step hL (𝟙 i.1) = idFactor i :=
  dif_pos ⟨rfl, rfl⟩

/-- The functors and isomorphisms of cocones between prescribed values. -/
def extensionData : ExtensionData.{max uC vC (w + 2), w, w + 1} F
    (Sigma.fst : Index L Large → C) where
  obj i := Cat.of i.2.value.carrier
  col i := i.2.col
  Good {i j} _ Φ := IsCocontinuousLinear (D := i.2.value) (E := j.2.value) Φ
  good_id i := isCocontinuousLinear_id i.2.value
  good_comp {i j l} _ _ _ _ h h' :=
    IsCocontinuousLinear.comp (D := i.2.value) (E := j.2.value) (E' := l.2.value) h h'
  good_path _ h := h
  fn f := (step hL f).fn
  good_fn f := (step hL f).good
  filler f := (step hL f).filler
  existsUnique {i j} f _ _ hΦ hΨ e :=
    i.2.existsUnique j.2.value (fun hi => j.2.isZeroCat (hL f hi)) hΦ hΨ e

theorem fn_id (i : Index L Large) : (extensionData hL).fn (𝟙 i.1) = 𝟭 i.2.value.carrier :=
  congrArg Factor.fn (step_id hL i)

theorem fillerApp_id (i : Index L Large) (X : {D : C // P D}) (d : X.1 ⟶ i.1) (x : F.obj X)
    (e : ((extensionData hL).fn (𝟙 i.1)).obj ((i.2.col.cocone.leg X d).obj x) =
      (i.2.col.cocone.leg X (d ≫ 𝟙 i.1)).obj x) :
    ((extensionData hL).fillerApp (i := i) (j := i) (𝟙 i.1) X d x).hom = eqToHom e :=
  filler_app_congr (step_id hL i) e
where
  filler_app_congr {s : Factor i.2.col (i.2.col.precomp (𝟙 i.1))} (hs : s = idFactor i)
      (e : s.fn.obj ((i.2.col.cocone.leg X d).obj x) =
        (i.2.col.cocone.leg X (d ≫ 𝟙 i.1)).obj x) :
      (s.filler.hom.hom.app X d).app x = eqToHom e := by
    subst hs
    refine (Category.id_comp _).trans ?_
    exact eqToHom_app (congrArg (i.2.col.cocone.leg X) (Category.comp_id d).symm) x

theorem mapId_eq (i : Index L Large) :
    (extensionData hL).mapId i = eqToIso (fn_id hL i) := by
  refine ((extensionData hL).eq_mapId fun X d x => ?_).symm
  rw [fillerApp_id hL i X d x (by rw [fn_id, Category.comp_id]; rfl)]
  exact (eqToHom_app (fn_id hL i) ((i.2.col.cocone.leg X d).obj x)).trans (eqToHom_trans _ _).symm

/-! ### The functors out of an object with the property -/

variable {D D' : {D : C // P D}} (hD : ¬ Large D.1) (hD' : ¬ Large D'.1)

/-- The index of an object with the property and its own value. -/
abbrev tautIndex (hD : ¬ Large D.1) : Index L Large :=
  ⟨D.1, Pick.taut D hD⟩

theorem step_out (hF : F.IsStrictId) (j : Index L Large) (f : D.1 ⟶ j.1) :
    ∃ e : (step hL (i := tautIndex (L := L) hD) (j := j) f).fn = j.2.col.cocone.leg D f,
      ∀ (X : {D : C // P D}) (d : X.1 ⟶ D.1) (x : F.obj X),
        ((step hL (i := tautIndex (L := L) hD) (j := j) f).filler.hom.hom.app X d).app x =
          eqToHom (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier =>
            Φ.obj (((F.map X D).obj ⟨d⟩).obj x)) e) ≫
            (j.2.col.cocone.cell d f (d ≫ f) rfl).inv.app x := by
  by_cases h : ∃ e : tautIndex (L := L) hD = j, f = eqToHom (congrArg Sigma.fst e)
  · obtain ⟨e₀, he₀⟩ := h
    subst e₀
    obtain rfl : f = 𝟙 D.1 := he₀.trans (eqToHom_refl _ _)
    rw [step_id]
    refine ⟨(hF.map_id D).symm, fun X d x => ?_⟩
    refine ((Category.id_comp _).trans (eqToHom_app
      (congrArg ((F.tautCocone D).cocone.leg X) (Category.comp_id d).symm) x)).trans ?_
    exact eqToHom_eq_comp_inv ((F.mapComp d (𝟙 D.1) (d ≫ 𝟙 D.1) rfl).app x) _ _
      (by rw [hF.map_id, Category.comp_id]; rfl)
      (hF.mapComp_id_app d _ rfl x (by rw [hF.map_id, Category.comp_id]; rfl))
  · rw [step, dif_neg h]
    refine ⟨congrArg (j.2.col.cocone.leg D) (Category.id_comp f), fun X d x => ?_⟩
    exact j.2.col.cocone.cell_inv_congr d (Category.id_comp f) _ rfl x

/-- The functor of a morphism out of an object with the property is the leg at it. -/
theorem fn_out (hF : F.IsStrictId) (j : Index L Large) (f : D.1 ⟶ j.1) :
    (extensionData hL).fn (i := tautIndex (L := L) hD) (j := j) f = j.2.col.cocone.leg D f :=
  (step_out hL hD hF j f).1

theorem fillerApp_out (hF : F.IsStrictId) (j : Index L Large) (f : D.1 ⟶ j.1)
    (X : {D : C // P D}) (d : X.1 ⟶ D.1) (x : F.obj X) :
    ((extensionData hL).fillerApp (i := tautIndex (L := L) hD) (j := j) f X d x).hom =
      eqToHom (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier =>
          Φ.obj (((F.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD hF j f)) ≫
        (j.2.col.cocone.cell d f (d ≫ f) rfl).inv.app x :=
  (step_out hL hD hF j f).2 X d x

theorem fillerApp_out_inv (hF : F.IsStrictId) (j : Index L Large) (f : D.1 ⟶ j.1)
    (X : {D : C // P D}) (d : X.1 ⟶ D.1) (x : F.obj X) :
    ((extensionData hL).fillerApp (i := tautIndex (L := L) hD) (j := j) f X d x).inv =
      (j.2.col.cocone.cell d f (d ≫ f) rfl).hom.app x ≫
        eqToHom (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier =>
          Φ.obj (((F.map X D).obj ⟨d⟩).obj x)) (fn_out hL hD hF j f)).symm :=
  inv_eq_comp_eqToHom _ ((j.2.col.cocone.cell d f (d ≫ f) rfl).app x) _
    (fillerApp_out hL hD hF j f X d x)

/-- The isomorphism of a path out of an object with the property is the action of the path. -/
theorem pathMap_out (hF : F.IsStrictId) (j : Index L Large) {f g : D.1 ⟶ j.1} (γ : Path f g) :
    ((extensionData hL).pathMap (i := tautIndex (L := L) hD) (j := j) γ).hom =
      eqToHom (fn_out hL hD hF j f) ≫ j.2.col.action.move D γ ≫
          eqToHom (fn_out hL hD hF j g).symm := by
  let θ : (extensionData hL).fn (i := tautIndex (L := L) hD) (j := j) f ≅
      (extensionData hL).fn (i := tautIndex (L := L) hD) (j := j) g :=
    eqToIso (fn_out hL hD hF j f) ≪≫ j.2.col.moveIso D γ ≪≫
      eqToIso (fn_out hL hD hF j g).symm
  refine (congrArg Iso.hom ((extensionData hL).eq_pathMap (i := tautIndex (L := L) hD)
    (j := j) γ (θ := θ) fun X d x => ?_)).symm
  refine Eq.trans ?_ (path_square ((j.2.col.cocone.cell d f (d ≫ f) rfl).app x)
    ((j.2.col.cocone.cell d g (d ≫ g) rfl).app x)
    (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier => Φ.obj (((F.map X D).obj ⟨d⟩).obj x))
      (fn_out hL hD hF j f))
    (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier => Φ.obj (((F.map X D).obj ⟨d⟩).obj x))
      (fn_out hL hD hF j g)) (fillerApp_out hL hD hF j f X d x)
    (fillerApp_out_inv hL hD hF j g X d x)
    (γ := (j.2.col.action.move D γ).app (((F.map X D).obj ⟨d⟩).obj x)) ?_)
  · exact congrArg₂ (· ≫ ·) (eqToHom_app (fn_out hL hD hF j f) _)
      (congrArg (_ ≫ ·) (eqToHom_app (fn_out hL hD hF j g).symm _))
  · have h := NatTrans.congr_app (j.2.col.action.move_precomp d γ
      (h := d ≫ f) (h' := d ≫ g) rfl rfl) x
    rw [SliceCocone.push_app] at h
    refine (congrArg (· ≫ _) h).trans ?_
    refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
    exact (Category.assoc _ _ _).trans
      ((congrArg (((j.2.col.action.move D γ).app (((F.map X D).obj ⟨d⟩).obj x)) ≫ ·)
        ((j.2.col.cocone.cell d g (d ≫ g) rfl).inv_hom_id_app x)).trans (Category.comp_id _))

/-- The comparison of a composite with a morphism between objects with the property is the
comparison of the cocone. -/
theorem mapComp_out (hF : F.IsStrictId) (j : Index L Large) (f : D.1 ⟶ D'.1) (g : D'.1 ⟶ j.1)
    (h : D.1 ⟶ j.1) (e : f ≫ g = h) :
    ((extensionData hL).mapComp (i := tautIndex (L := L) hD) (j := tautIndex hD')
        (l := j) f g h e).hom =
      eqToHom (fn_out hL hD hF j h) ≫ (j.2.col.cocone.cell f g h e).hom ≫
        eqToHom (congrArg₂ (· ⋙ ·) (fn_out hL hD hF (tautIndex (L := L) hD') f)
          (fn_out hL hD' hF j g)).symm := by
  let θ : (extensionData hL).fn (i := tautIndex (L := L) hD) (j := j) h ≅
      (extensionData hL).fn (i := tautIndex (L := L) hD) (j := tautIndex hD') f ⋙
        (extensionData hL).fn (i := tautIndex (L := L) hD') (j := j) g :=
    eqToIso (fn_out hL hD hF j h) ≪≫ j.2.col.cocone.cell f g h e ≪≫
      eqToIso (congrArg₂ (· ⋙ ·) (fn_out hL hD hF (tautIndex (L := L) hD') f)
        (fn_out hL hD' hF j g)).symm
  refine (congrArg Iso.hom ((extensionData hL).eq_mapComp (i := tautIndex (L := L) hD)
    (j := tautIndex hD') (l := j) f g h e (θ := θ) fun X d x => ?_)).symm
  have hassoc : (d ≫ f) ≫ g = d ≫ h := (Category.assoc d f g).trans (congrArg (d ≫ ·) e)
  refine Eq.trans ?_ (comp_square
    (congrArg (fun Φ : F.obj D ⥤ j.2.value.carrier => Φ.obj (((F.map X D).obj ⟨d⟩).obj x))
      (congrArg₂ (· ⋙ ·) (fn_out hL hD hF (tautIndex (L := L) hD') f)
        (fn_out hL hD' hF j g)).symm)
    ((j.2.col.cocone.cell d h (d ≫ h) rfl).app x)
    (congrArg (fun a => (j.2.col.cocone.leg X a).obj x) hassoc.symm)
    (congrArg (fun a => (j.2.col.cocone.leg X a).obj x) hassoc)
    (congrArg (fun Φ : F.obj D' ⥤ j.2.value.carrier => Φ.obj (((F.map X D').obj ⟨d ≫ f⟩).obj x))
      (fn_out hL hD' hF j g)).symm
    (fillerApp_out hL hD hF j h X d x)
    (fillerApp_out_inv hL hD' hF j g X (d ≫ f) x)
    (eqToHom_comp_map (fn_out hL hD' hF j g)
      (congrArg (fun Φ : F.obj D ⥤ F.obj D' => Φ.obj (((F.map X D).obj ⟨d⟩).obj x))
        (fn_out hL hD hF (tautIndex (L := L) hD') f)).symm
      (fillerApp_out_inv hL hD hF (tautIndex (L := L) hD') f X d x) _ _)
    (j.2.col.cocone.cell_hom_congr (w' := hassoc) hassoc x)
    (j.2.col.cocone.cell_comp d f (d ≫ f) g h (d ≫ h) rfl e rfl hassoc x).symm)
  exact congrArg₂ (· ≫ ·) (eqToHom_app (fn_out hL hD hF j h) _)
    (congrArg (_ ≫ ·) (eqToHom_app
      (congrArg₂ (· ⋙ ·) (fn_out hL hD hF (tautIndex (L := L) hD') f)
        (fn_out hL hD' hF j g)).symm _))

end LinearStructure

end FactorizationHomology.Bridge.DiskFunctor

end
