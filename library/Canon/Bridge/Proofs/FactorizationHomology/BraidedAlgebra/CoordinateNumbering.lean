/-
The coordinates of configurations inside several discs, computed at numberings.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.CoordinateValue
import Canon.Bridge.Proofs.FactorizationHomology.DiscSystems.Cocone

/-!
# Coordinates at numberings

The coordinate of a configuration in one of the discs is the value of the cocone at the small
discs inside it, numbered in any way. At numberings fitting an operation, the operation on the
coordinates is that of the cocone, in the disc it touches, and a cast in the others.

## Main definitions

* `HalfPlane.wholeCocone`: a cocone of the half plane at configurations in the whole disc.
* `HalfPlane.subConfig`: the discs inside one of the discs, numbered.
* `HalfPlane.numberedValAt`, `HalfPlane.coordAt`: coordinates at numberings.

## Main results

* `coordAt_natural`, `coordAt_map`: they are natural in labels and paths.
* `coordOps_relabel`, `coordOps_fuse`, `coordOps_fuse_of_ne`, `coordOps_unit`,
  `coordOps_unit_of_ne`: the operations.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u vE uE

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  {E : Type uE} [Category.{vE} E] [Preadditive E] [Linear k E]
  (σ : DiscCocone k A E orientation) {n m r s : ℕ}

/-- The cocone at the configurations inside the whole disc. -/
def wholeCocone : DiscSystem.Cocone (DiscSystem.conf 1) A E k :=
  ((DiscSystem.discEquivalence orientation).inverse.obj σ).comap
    ((DiscSystem.disc orientation).orbitMap whole)

/-- The discs inside one of the containing discs, numbered. -/
def subConfig (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) : DiscConfiguration m 1 where
  target _ := 0
  centre a := d.centre (ν a).1
  scale a := d.scale (ν a).1
  scale_ne_zero _ := d.scale_ne_zero _
  inside _ := d.inside _
  separated a b hab _ := d.separated _ _ (fun e => hab (ν.injective (Subtype.ext e)))
    (Option.some_injective _ ((ν a).2.trans (ν b).2.symm))

/-- On the half plane they are the numbered discs of the morphism. -/
theorem numbered_ofConfig (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) :
    numbered ν ((Mor.ofConfig d).2 i) = (subConfig d ν).precomp whole :=
  Emb.ext' fun _ _ => rfl

/-- Equal discs at numberings give equal configurations. -/
theorem subConfig_eq {r' : ℕ} {d : DiscConfiguration r n} {d' : DiscConfiguration r' n}
    {i : Fin n} {ν : Fin m ≃ Fibre (Mor.ofConfig d).index i}
    {ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i}
    (hc : ∀ a, d.centre (ν a).1 = d'.centre (ν' a).1)
    (hs : ∀ a, d.scale (ν a).1 = d'.scale (ν' a).1) : subConfig d ν = subConfig d' ν' :=
  DiscConfiguration.ext rfl (funext hc) (funext hs)

/-- The coordinate at a morphism, at a numbering. -/
def numberedValAt {f : Mor r n} {i : Fin n} (ν : Fin m ≃ Fibre f.index i) (X : Fin r → A) :
    ((Val σ r n).obj ⟨f⟩).obj X i ≅ σ.value.obj (numbered ν (f.2 i)) fun a => X (ν a).1 :=
  (atNumbering σ ν (f.2 i) fun j : Fibre f.index i => X j.1).symm

/-- Equal morphisms and labels have equal coordinates at corresponding numberings. -/
theorem eqToHom_valAt {f f' : Mor r n} (h : f = f') {i : Fin n} (ν : Fin m ≃ Fibre f.index i)
    (ν' : Fin m ≃ Fibre f'.index i) (hν : ∀ a, (ν a).1 = (ν' a).1) {X X' : Fin r → A}
    (hX : X = X') :
    eqToHom (congrArg₂ (fun g Y => ((Val σ r n).obj ⟨g⟩).obj Y i) h hX) ≫
        (numberedValAt σ ν' X').hom =
      (numberedValAt σ ν X).hom ≫ (σ.value.cast (e := numbered ν (f.2 i))
        (e' := numbered ν' (f'.2 i))
        (by subst h; exact congrArg (fun ρ => numbered ρ (f.2 i)) (Equiv.ext fun a =>
          Subtype.ext (hν a)))
        (by subst hX; exact funext fun a => congrArg X (hν a))).hom := by
  subst h hX
  obtain rfl : ν = ν' := Equiv.ext fun a => Subtype.ext (hν a)
  simp [DiscValue.cast]

/-- A comparison along a bijection, at corresponding numberings. -/
theorem reindex_atNumbering {K L : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K]
    [TopologicalSpace L] [DiscreteTopology L] [Finite L] (u : L ≃ K) (μ : Fin m ≃ L)
    (ν : Fin m ≃ K) (hu : ∀ a, u (μ a) = ν a) {e : Emb K} {e' : Emb L} {X : K → A} {X' : L → A}
    (he : e' = Emb.select u u.injective e) (hX : X' = X ∘ u) :
    (reindex σ u he hX).hom ≫ (atNumbering σ ν e X).inv = (atNumbering σ μ e' X').inv ≫
      (σ.value.cast (e := numbered μ e') (e' := numbered ν e)
        (by subst he; exact congrArg (fun ρ => numbered ρ e) (Equiv.ext hu : μ.trans u = ν))
        (by subst hX; exact funext fun i => congrArg X (hu i))).hom := by
  obtain rfl : μ.trans u = ν := Equiv.ext hu
  rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
  exact congrArg Iso.hom (atNumbering_reindex σ u μ he hX)

/-- The coordinate in one of the discs, at a numbering of the small discs inside it. -/
def coordAt (d : DiscConfiguration r n) {i : Fin n} (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i)
    (X : Fin r → A) :
    ((coordValue σ n r).obj ⟨d⟩).obj X i ≅
      (wholeCocone σ).value.obj (subConfig d ν) fun a => X (ν a).1 :=
  numberedValAt σ ν X ≪≫ σ.value.cast (numbered_ofConfig d ν) rfl

/-- Coordinates are natural in the labels. -/
theorem coordAt_natural (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) {X Y : Fin r → A} (φ : X ⟶ Y) :
    ((coordValue σ n r).obj ⟨d⟩).map φ i ≫ (coordAt σ d ν Y).hom =
      (coordAt σ d ν X).hom ≫ (((wholeCocone σ).value m).obj ⟨subConfig d ν⟩).map
        fun a => φ (ν a).1 := by
  have h := atNumbering_natural σ ν ((Mor.ofConfig d).2 i)
    (X := fun j => X j.1) (Y := fun j => Y j.1) fun j => φ j.1
  have hc : ∀ {e e' : DiscEmbeddings orientation m} (he : e = e') {Z Z' : Fin m → A} (f : Z ⟶ Z'),
      ((σ.value m).obj ⟨e⟩).map f ≫ (σ.value.cast he rfl).hom =
        (σ.value.cast he rfl).hom ≫ ((σ.value m).obj ⟨e'⟩).map f := by
    intro e e' he Z Z' f
    subst he
    simp [DiscValue.cast]
  have key : ∀ {Z Z' W W' U U' : E} (M : Z ⟶ Z') (aX : W ≅ Z) (aY : W' ≅ Z') (g : W ⟶ W')
      (cX : W ⟶ U) (cY : W' ⟶ U') (N : U ⟶ U'), g ≫ aY.hom = aX.hom ≫ M → g ≫ cY = cX ≫ N →
        M ≫ aY.inv ≫ cY = (aX.inv ≫ cX) ≫ N := by
    intro Z Z' W W' U U' M aX aY g cX cY N h₁ h₂
    rw [Category.assoc, ← h₂, Iso.eq_inv_comp, ← reassoc_of% h₁, Iso.hom_inv_id_assoc]
  exact key _ _ _ _ _ _ _ h (hc _ _)

/-- The discs inside one disc along a path of configurations. -/
def subPath {d d' : DiscConfiguration r n} (P : Path d d') {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i)
    (hν : ∀ a, (ν a).1 = (ν' a).1) : Path (subConfig d ν) (subConfig d' ν') where
  toFun t := subConfig (P t) (i := i) (ν.trans (Equiv.subtypeEquivRight fun j => by
    rw [show (Mor.ofConfig d).index = (Mor.ofConfig (P t)).index from
      (Mor.index_path (P.map ofConfigMap.continuous) t).symm]))
  continuous_toFun := continuous_induced_rng.2 (continuous_const.prodMk
    ((continuous_pi fun a => (continuous_apply (ν a).1).comp
      (continuous_centre.comp P.continuous)).prodMk
      (continuous_pi fun a => (continuous_apply (ν a).1).comp
        (continuous_scale.comp P.continuous))))
  source' := subConfig_eq (fun _ => by simp) fun _ => by simp
  target' := subConfig_eq (fun a => by simp [hν a]) fun a => by simp [hν a]

/-- Coordinates are natural along paths of configurations. -/
theorem coordAt_map {d d' : DiscConfiguration r n} (P : Path d d') {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (ν' : Fin m ≃ Fibre (Mor.ofConfig d').index i)
    (hν : ∀ a, (ν a).1 = (ν' a).1) (X : Fin r → A) :
    ((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨d'⟩)
        (Path.Homotopic.Quotient.mk P)).app X i ≫ (coordAt σ d' ν' X).hom =
      (coordAt σ d ν X).hom ≫
        ((wholeCocone σ).value.transport (subPath P ν ν' hν) fun a => X (ν a).1).hom ≫
          ((wholeCocone σ).value.cast rfl (funext fun a => congrArg X (hν a))).hom := by
  obtain ⟨t', c', s', h₁, h₂, h₃⟩ := d'
  obtain rfl : d.target = t' := funext fun j => Option.some_injective _
    (congrFun (Mor.index_eq_of_joined ⟨P.map ofConfigMap.continuous⟩) j)
  obtain rfl : ν = ν' := Equiv.ext fun a => Subtype.ext (hν a)
  obtain ⟨P', hP'⟩ := Mor.exists_path
    (show Path (⟨(Mor.ofConfig d).index, (Mor.ofConfig d).2⟩ : Mor r n)
      ⟨(Mor.ofConfig d).index, (Mor.ofConfig ⟨d.target, c', s', h₁, h₂, h₃⟩).2⟩ from
        P.map ofConfigMap.continuous)
  have hV : ((coordValue σ n r).map (X := ⟨d⟩) (Y := ⟨⟨d.target, c', s', h₁, h₂, h₃⟩⟩)
      (Path.Homotopic.Quotient.mk P)).app X i =
        (valueTransport σ (P'.map (continuous_apply i)) fun j => X j.1).hom := by
    refine (congrArg (fun q => ((Val σ r n).map q).app X i) ?_).trans (Val_map_app σ P' X i)
    exact (congrArg Path.Homotopic.Quotient.mk hP').symm
  have ht : ∀ t : unitInterval,
      numbered ν (P'.toFun t i) = (subPath P ν ν hν t).precomp whole := fun t => by
    have disc : ∀ {f g : Mor r n} (e : f = g) (j : Fin r) (x : Fin n) (hf : f.index j = some x)
        (hg : g.index j = some x) (z : PlaneDisc), f.disc j x hf z = g.disc j x hg z := by
      rintro f g rfl j x hf hg z
      rfl
    have e : (⟨(Mor.ofConfig d).index, P'.toFun t⟩ : Mor r n) = Mor.ofConfig (P t) :=
      congrArg (fun γ : Path _ _ => γ t) hP'
    exact Emb.ext' fun a z => disc e (ν a).1 i (ν a).2
      ((congrFun (congrArg Mor.index e) _).symm.trans (ν a).2) z
  have tc : ∀ {a b a' b' : DiscEmbeddings orientation m} (p : Path a b) (q : Path a' b')
      (_ : ∀ t, p t = q t) (ea : a = a') (eb : b = b') (Y : Fin m → A),
      (σ.value.transport p Y).hom ≫ (σ.value.cast eb rfl).hom =
        (σ.value.cast ea rfl).hom ≫ (σ.value.transport q Y).hom := by
    intro a b a' b' p q h ea eb Y
    subst ea eb
    obtain rfl : p = q := Path.ext (funext h)
    simp [DiscValue.cast]
  have hc := tc ((P'.map (continuous_apply i)).map (numbered ν).continuous)
    ((subPath P ν ν hν).map
      (((DiscSystem.disc orientation).orbitMap whole).toMap m).continuous)
    ht (numbered_ofConfig d ν) (numbered_ofConfig ⟨d.target, c', s', h₁, h₂, h₃⟩ ν)
    fun a => X (ν a).1
  have ha := congrArg Iso.hom (atNumbering_transport σ ν (P'.map (continuous_apply i))
    fun j : Fibre (Mor.ofConfig d).index i => X j.1)
  have key : ∀ {Z Z' W W' U U' : E} (M : Z ⟶ Z') (aX : W ≅ Z) (aY : W' ≅ Z') (g : W ⟶ W')
      (cX : W ⟶ U) (cY : W' ⟶ U') (N : U ⟶ U'), g ≫ aY.hom = aX.hom ≫ M → g ≫ cY = cX ≫ N →
        M ≫ aY.inv ≫ cY = (aX.inv ≫ cX) ≫ N := by
    intro Z Z' W W' U U' M aX aY g cX cY N h₄ h₅
    rw [Category.assoc, ← h₅, Iso.eq_inv_comp, ← reassoc_of% h₄, Iso.hom_inv_id_assoc]
  refine (congrArg (· ≫ _) hV).trans ((key _ _ _ _ _ _ _ ha hc).trans ?_)
  exact congrArg (_ ≫ ·) (Category.comp_id _).symm

omit [MonoidalCategory A] [BraidedCategory A] [BalancedBraided A] [Preadditive A] in
/-- A cast of tuples, entry by entry. -/
theorem eqToHom_tuple {B : Type*} [Category B] {ι : Type} {x y : ι → B} (h : x = y) (i : ι) :
    eqToHom h i = eqToHom (congrFun h i) := by
  subst h
  rfl

/-- Three casts in a row are one. -/
theorem eqToHom_three {B : Type*} [Category B] {P Q R S : B} (a : P = Q) (b : Q = R)
    (c : R = S) : eqToHom a ≫ eqToHom b ≫ eqToHom c = eqToHom (a.trans (b.trans c)) := by
  subst a b c
  simp

/-- Two casts in a row and three agree. -/
theorem eqToHom_two_three {B : Type*} [Category B] {P Q R U V : B} (a : P = Q) (b : Q = R)
    (c : P = U) (d : U = V) (e : V = R) :
    eqToHom a ≫ eqToHom b = eqToHom c ≫ eqToHom d ≫ eqToHom e := by
  subst a b c d
  simp

/-- A morphism followed by casts. -/
theorem comp_eqToHom_three {B : Type*} [Category B] {O P Q R S U : B} (v : O ⟶ P) (a : P = Q)
    (b : Q = R) (c : R = S) (e : P = U) (f : U = S) :
    v ≫ eqToHom a ≫ eqToHom b ≫ eqToHom c = (v ≫ eqToHom e) ≫ eqToHom f := by
  subst a b c e
  simp

/-- Renumbering before a morphism is a cast at corresponding numberings. -/
theorem inertIso_valAt {l : ℕ} (q : Fin l → Option (Fin r)) (hq : Mor.IsInert q) (g : Mor r n)
    {i : Fin n} (μ : Fin m ≃ Fibre ((Mor.inert q hq).comp g).index i)
    (ν : Fin m ≃ Fibre g.index i) (hμ : ∀ a, q (μ a).1 = some (ν a).1) (x : Fin l → A) :
    ∃ (hd : numbered μ (((Mor.inert q hq).comp g).2 i) = numbered ν (g.2 i))
      (hX : (fun a => x (μ a).1) = fun a => (inertLabel q hq).obj x (ν a).1),
      ((inertIso σ q hq).hom.app ⟨g⟩).app x i ≫ (numberedValAt σ ν ((inertLabel q hq).obj x)).hom =
        (numberedValAt σ μ x).hom ≫ (σ.value.cast hd hX).hom := by
  obtain ⟨p, G⟩ := g
  have hu : ∀ a, inertEquiv q hq p i (μ a) = ν a := fun a => Subtype.ext (congrArg Subtype.val
    (congrArg Sigma.fst (Mor.mid_eq (p := q) (q := p) (x := i) (μ a) (hμ a) (ν a).2)))
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rw [inertIso_hom_app]
    exact reindex_atNumbering σ (inertEquiv q hq p i) μ ν hu _ _

/-- An operation followed by a coordinate, one factor at a time. -/
theorem eqToHom_comp_app_valAt {i : Fin n} {a b : Fin n → E} {f : Mor r n} {Y : Fin r → A}
    (h₁ : a = b) (g : b ⟶ ((Val σ r n).obj ⟨f⟩).obj Y) (ν : Fin m ≃ Fibre f.index i) {Z : E}
    (c : σ.value.obj (numbered ν (f.2 i)) (fun j => Y (ν j).1) ⟶ Z) {T T₀ : E} {v : b i ⟶ T}
    {c' : T ⟶ σ.value.obj (numbered ν (f.2 i)) fun j => Y (ν j).1} {v₀ : a i ⟶ T₀} {c₁ : T₀ ⟶ T}
    (e₂ : g i ≫ (numberedValAt σ ν Y).hom = v ≫ c') (e₁ : eqToHom (congrFun h₁ i) ≫ v = v₀ ≫ c₁) :
    (eqToHom h₁ ≫ g) i ≫ (numberedValAt σ ν Y).hom ≫ c = v₀ ≫ c₁ ≫ c' ≫ c := by
  subst h₁
  show (𝟙 (a i) ≫ g i) ≫ _ = _
  rw [Category.id_comp, reassoc_of% e₂]
  simpa using congrArg (· ≫ c' ≫ c) e₁

/-- Forgetting on the coordinates is a step of values. -/
theorem coordOps_unit_iso (r : ℕ) : (coordOps σ n).unit r =
    coordStep σ (DiscConfiguration.drop r) rfl (dropIso σ r) := rfl

/-- Splitting on the coordinates is a step of values. -/
theorem coordOps_fuse_iso (r : ℕ) : (coordOps σ n).fuse r =
    coordStep σ (DiscConfiguration.pair r) rfl (pairIso σ r) := rfl

/-- Forgetting on the coordinates at one configuration. -/
theorem unitAt_coordOps (d : DiscConfiguration (r + 1) n) (X : Fin r → A) :
    ((coordOps σ n).unitAt d X).hom =
      ((coordStep σ (DiscConfiguration.drop r) rfl (dropIso σ r)).hom.app ⟨d⟩).app X :=
  congrArg (fun q => (q.hom.app ⟨d⟩).app X) (coordOps_unit_iso σ r)

/-- Splitting on the coordinates at one configuration. -/
theorem fuseAt_coordOps (d : DiscConfiguration (r + 1) n) (X : Fin (r + 2) → A) :
    ((coordOps σ n).fuseAt d X).hom =
      ((coordStep σ (DiscConfiguration.pair r) rfl (pairIso σ r)).hom.app ⟨d⟩).app X :=
  congrArg (fun q => (q.hom.app ⟨d⟩).app X) (coordOps_fuse_iso σ r)

/-- A renumbering step of values at one object. -/
theorem relabelStep_app {B C D : Type*} [Category B] [Category C] [Category D] {pre : C ⥤ C}
    {V : C ⥤ B ⥤ D} {R L : B ⥤ B} (st : pre ⋙ V ≅ V ⋙ (Functor.whiskeringLeft B B D).obj L)
    (ρ : R ⋙ L ≅ 𝟭 B) {q : pre ⋙ V ⋙ (Functor.whiskeringLeft B B D).obj R ≅ V}
    (hq : q = (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight st _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft V
        (show (Functor.whiskeringLeft B B D).obj L ⋙ (Functor.whiskeringLeft B B D).obj R ≅ 𝟭 _
          from (Functor.whiskeringLeft B B D).mapIso ρ ≪≫ Functor.whiskeringLeftObjIdIso) ≪≫
      Functor.rightUnitor _) (e : C) (X : B) :
    ((q.app e).app X).hom = (st.hom.app e).app (R.obj X) ≫ (V.obj e).map (ρ.hom.app X) := by
  subst hq
  simp

/-- Renumbering on the coordinates at one configuration. -/
theorem relabelAt_coordOps (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) (X : Fin r → A) :
    ((coordOps σ n).relabelAt τ d X).hom =
      ((coordStep σ (DiscConfiguration.relabel τ) (ofConfig_relabel τ)
          (inertIso σ (fun i => some (τ i)) (Mor.isInert_equiv τ))).hom.app ⟨d⟩).app
            ((DiscTuple.relabel A τ).obj X) ≫
        ((coordValue σ n r).obj ⟨d⟩).map ((relabelInertIso τ).hom.app X) :=
  relabelStep_app (q := (coordOps σ n).relabel τ) _ _ rfl _ X

/-- The operations at numberings: renumbering is a cast. -/
theorem coordOps_relabel (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1)
    (X : Fin r → A)
    (hd : subConfig (compConfig (DiscConfiguration.relabel τ) d) μ = subConfig d ν)
    (hX : (fun a => (X ∘ τ) (μ a).1) = fun a => X (ν a).1) :
    ((coordOps σ n).relabelAt τ d X).hom i ≫ (coordAt σ d ν X).hom =
      (coordAt σ _ μ (X ∘ τ)).hom ≫ ((wholeCocone σ).value.cast hd hX).hom := by
  have e : ((coordOps σ n).relabelAt τ d X).hom =
      ((coordStep σ (DiscConfiguration.relabel τ) (ofConfig_relabel τ)
          (inertIso σ (fun i => some (τ i)) (Mor.isInert_equiv τ))).hom.app ⟨d⟩).app (X ∘ τ) ≫
        ((coordValue σ n r).obj ⟨d⟩).map ((relabelInertIso τ).hom.app X) := by
    exact relabelAt_coordOps σ τ d X
  have hl : (relabelInertIso τ).hom.app X = eqToHom (funext fun j => congrArg X
      (Option.some_injective _ (Mor.isInert_equiv τ j).choose_spec.1)) :=
    funext fun j => (eqToHom_tuple _ j).symm
  rw [e, coordStep_app, hl, eqToHom_map]
  obtain ⟨hd', hX', hi⟩ := inertIso_valAt σ (fun i => some (τ i)) (Mor.isInert_equiv τ)
    (Mor.ofConfig d) μ ν (fun a => congrArg some (h a)) (X ∘ τ)
  have split : ∀ {a b c c' : Fin n → E} {Z : E} (h₁ : a = b) (f : b ⟶ c) (h₂ : c = c')
      (g : c' i ⟶ Z), ((eqToHom h₁ ≫ f) ≫ eqToHom h₂) i ≫ g =
        eqToHom (congrFun h₁ i) ≫ f i ≫ eqToHom (congrFun h₂ i) ≫ g := by
    rintro a b c c' Z rfl f rfl g
    simp
  refine (split _ _ _ _).trans ?_
  have key : ∀ {P Q R S T T₁ T₂ T₃ U V : E} (h₁ : P = Q) (f : Q ⟶ R) (h₂ : R = S)
      (vX : S ⟶ T) (vL : R ⟶ T₁) (vμ : Q ⟶ T₂) (v₀ : P ⟶ T₃) (c₄ : T₁ ⟶ T) (c' : T₂ ⟶ T₁)
      (c₁ : T₃ ⟶ T₂) (cX : T ⟶ U) (c₀ : T₃ ⟶ V) (cd : V ⟶ U),
      eqToHom h₂ ≫ vX = vL ≫ c₄ → f ≫ vL = vμ ≫ c' → eqToHom h₁ ≫ vμ = v₀ ≫ c₁ →
      c₁ ≫ c' ≫ c₄ ≫ cX = c₀ ≫ cd →
        eqToHom h₁ ≫ f ≫ eqToHom h₂ ≫ vX ≫ cX = (v₀ ≫ c₀) ≫ cd := by
    intro P Q R S T T₁ T₂ T₃ U V h₁ f h₂ vX vL vμ v₀ c₄ c' c₁ cX c₀ cd e₂ e₃ e₁ e₄
    rw [reassoc_of% e₂, reassoc_of% e₃, reassoc_of% e₁, Category.assoc, e₄]
  refine key _ _ _ _ _ _ _ _ _ _ _ _ _
    (eqToHom_valAt σ rfl ν ν (fun _ => rfl) (funext fun j => congrArg X
      (Option.some_injective _ (Mor.isInert_equiv τ j).choose_spec.1))) hi
    (eqToHom_valAt σ ((ofConfig_compConfig _ d).trans
      (congrArg (Mor.comp · _) (ofConfig_relabel τ))) μ μ (fun _ => rfl) rfl) ?_
  simp [DiscValue.cast, DiscSystem.Value.cast]
  exact (eqToHom_three _ _ _).trans (eqToHom_trans _ _).symm

/-- Pulled back splitting at one family. -/
theorem pullback_fuseAt {S T : DiscSystem} (φ : DiscSystem.Map S T) {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] {V : DiscSystem.Value T B D} (O : DiscSystem.Ops V) {p : ℕ}
    (y : S.Y (p + 1)) (X : Fin (p + 2) → B) :
    ((O.pullback φ).fuseAt y X).hom =
      (V.cast (φ.toMap_pre _ y) rfl).hom ≫ (O.fuseAt (φ.toMap _ y) X).hom := by
  simp [DiscSystem.Ops.pullback, DiscSystem.Ops.fuseAt, DiscSystem.Map.preIso,
    DiscSystem.Value.cast, eqToHom_map, eqToHom_app]
  rfl

/-- Pulled back forgetting at one family. -/
theorem pullback_unitAt {S T : DiscSystem} (φ : DiscSystem.Map S T) {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] {V : DiscSystem.Value T B D} (O : DiscSystem.Ops V) {p : ℕ}
    (y : S.Y (p + 1)) (X : Fin p → B) :
    ((O.pullback φ).unitAt y X).hom =
      (V.cast (φ.toMap_pre _ y) rfl).hom ≫ (O.unitAt (φ.toMap _ y) X).hom := by
  simp [DiscSystem.Ops.pullback, DiscSystem.Ops.unitAt, DiscSystem.Map.preIso,
    DiscSystem.Value.cast, eqToHom_map, eqToHom_app]
  rfl

/-- Pulled back renumbering at one family. -/
theorem pullback_relabelAt {S T : DiscSystem} (φ : DiscSystem.Map S T) {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] {V : DiscSystem.Value T B D} (O : DiscSystem.Ops V) {p : ℕ}
    (π : Equiv.Perm (Fin p)) (y : S.Y p) (X : Fin p → B) :
    ((O.pullback φ).relabelAt π y X).hom =
      (V.cast (φ.toMap_pre _ y) rfl).hom ≫ (O.relabelAt π (φ.toMap _ y) X).hom := by
  simp [DiscSystem.Ops.pullback, DiscSystem.Ops.relabelAt, DiscSystem.Map.preIso,
    DiscSystem.Value.cast, eqToHom_map, eqToHom_app]
  rfl

/-- In the disc of the split disc, splitting is that of the cocone. -/
theorem coordOps_fuse (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin (r + 2) → A)
    (hd : subConfig (compConfig (DiscConfiguration.pair r) d)
        (pairNumbering r (Mor.ofConfig d).index i h ν) =
      compConfig (DiscConfiguration.pair s)
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)))
    (hX : (DiscTuple.merge A s).obj
        (fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1) =
      fun a => (DiscTuple.merge A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    ((coordOps σ n).fuseAt d X).hom i ≫
        (coordAt σ d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.merge A r).obj X)).hom =
      (coordAt σ (compConfig (DiscConfiguration.pair r) d)
          (pairNumbering r (Mor.ofConfig d).index i h ν) X).hom ≫
        ((wholeCocone σ).value.cast hd rfl).hom ≫
        ((wholeCocone σ).ops.fuseAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
          fun a => X (pairNumbering r (Mor.ofConfig d).index i h ν a).1).hom ≫
        ((wholeCocone σ).value.cast rfl hX).hom := by
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let ν₂ := pairNumbering r (Mor.ofConfig d).index i h ν
  let Y : Fin (s + 2) → A := fun a => X (ν₂ a).1
  have e := fuseAt_coordOps σ d X
  have hp : ((pairIso σ r).hom.app ⟨Mor.ofConfig d⟩).app X i =
      (numberedValAt σ (f := (pairMor r).comp (Mor.ofConfig d)) ν₂ X).hom ≫
        (σ.value.cast (compAt_pair r _ i h ν (Mor.ofConfig d).2) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse (numbered ν₁ ((Mor.ofConfig d).2 i)) Y).hom ≫
        (σ.value.cast rfl hX).hom ≫ (numberedValAt σ ν₁ ((DiscTuple.merge A r).obj X)).inv := by
    refine (congrArg Iso.hom (pairCell_pos σ r _ i h ν (Mor.ofConfig d).2 X)).trans ?_
    rfl
  have hw : ((wholeCocone σ).ops.fuseAt (subConfig d ν₁) Y).hom =
      (σ.value.cast (show (compConfig (DiscConfiguration.pair s) (subConfig d ν₁)).precomp whole =
          (DiscConfiguration.pair s).precomp ((subConfig d ν₁).precomp whole) from
        DiscEmbeddings.ext fun a z => congrArg (whole : DiscEmbeddings orientation 1).1
          (toFun_compConfig _ _ (a, z))) rfl).hom ≫
        (DiscValue.fuseAt σ.fuse ((subConfig d ν₁).precomp whole) Y).hom := by
    exact pullback_fuseAt ((DiscSystem.disc orientation).orbitMap whole)
      ((DiscSystem.discEquivalence orientation).inverse.obj σ).ops _ _
  have op : ∀ {a a' : DiscEmbeddings orientation (s + 1)} (ha : a = a'),
      (DiscValue.fuseAt σ.fuse a Y).hom ≫
          (σ.value.cast rfl hX).hom ≫ (σ.value.cast ha rfl).hom =
        (σ.value.cast (congrArg (DiscConfiguration.pair s).precomp ha) rfl).hom ≫
          (DiscValue.fuseAt σ.fuse a' Y).hom ≫ (σ.value.cast rfl hX).hom := by
    rintro a a' rfl
    simp [DiscValue.cast]
  have key : ∀ {P Q R R₁ R₂ R₃ T T₀ U V V' W W' : E} (h₁ : P = Q) (v₂ : Q ⟶ T) (c : T ⟶ R)
      (o : R ⟶ R₁) (cX : R₁ ⟶ R₂) (v₁ : R₃ ≅ R₂) (cN : R₂ ⟶ U) (v₀ : P ⟶ T₀) (c₁ : T₀ ⟶ T)
      (c₀ : T₀ ⟶ V) (cd : V ⟶ V') (cw : V' ⟶ W) (cP : R ⟶ W) (o' : W ⟶ W') (cX' : W' ⟶ U),
      o ≫ cX ≫ cN = cP ≫ o' ≫ cX' → eqToHom h₁ ≫ v₂ = v₀ ≫ c₁ →
      c₁ ≫ c ≫ cP = c₀ ≫ cd ≫ cw →
        (eqToHom h₁ ≫ v₂ ≫ c ≫ o ≫ cX ≫ v₁.inv) ≫ v₁.hom ≫ cN =
          (v₀ ≫ c₀) ≫ cd ≫ (cw ≫ o') ≫ cX' := by
    intro P Q R R₁ R₂ R₃ T T₀ U V V' W W' h₁ v₂ c o cX v₁ cN v₀ c₁ c₀ cd cw cP o' cX' e₂ e₁ e₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc, e₂, reassoc_of% e₁]
    rw [reassoc_of% e₃]
  rw [e, coordStep_app]
  have split : ∀ {a b c : Fin n → E} {Z : E} (h₁ : a = b) (f : b ⟶ c) (g : c i ⟶ Z),
      (eqToHom h₁ ≫ f) i ≫ g = (eqToHom (congrFun h₁ i) ≫ f i) ≫ g := by
    rintro a b c Z rfl f g
    simp
  refine (split _ _ _).trans ?_
  refine (congrArg (fun q => (_ ≫ q) ≫ _) hp).trans ?_
  refine Eq.trans ?_ (congrArg (fun q => _ ≫ _ ≫ q ≫ _) hw).symm
  refine key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (op (numbered_ofConfig d ν₁))
    (eqToHom_valAt σ (ofConfig_compConfig _ d) ν₂ ν₂ (fun _ => rfl) rfl) ?_
  simp [DiscValue.cast, DiscSystem.Value.cast]
  exact (eqToHom_three _ _ _).trans (eqToHom_three _ _ _).symm

/-- Away from the disc of the split disc, splitting is a cast. -/
theorem coordOps_fuse_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1 = (ν a).1.succ)
    (X : Fin (r + 2) → A)
    (hd : subConfig (compConfig (DiscConfiguration.pair r) d) μ = subConfig d ν)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.merge A r).obj X (ν a).1) :
    ((coordOps σ n).fuseAt d X).hom i ≫ (coordAt σ d ν ((DiscTuple.merge A r).obj X)).hom =
      (coordAt σ (compConfig (DiscConfiguration.pair r) d) μ X).hom ≫
        ((wholeCocone σ).value.cast hd hX).hom := by
  let μ' : Fin m ≃ Fibre (fun i => ((pairMor r).index i).bind (Mor.ofConfig d).index) i := μ
  have hu : ∀ a, pairEquiv r (Mor.ofConfig d).index i h (μ' a) = ν a := fun a =>
    (congrArg (pairEquiv r (Mor.ofConfig d).index i h) (show μ' a =
      (pairEquiv r (Mor.ofConfig d).index i h).symm (ν a) from Subtype.ext (hμ a))).trans
      (Equiv.apply_symm_apply _ _)
  have e := fuseAt_coordOps σ d X
  have hp : ((pairIso σ r).hom.app ⟨Mor.ofConfig d⟩).app X i ≫
      (numberedValAt σ ν ((DiscTuple.merge A r).obj X)).hom =
      (numberedValAt σ (f := (pairMor r).comp (Mor.ofConfig d)) μ' X).hom ≫ _ :=
    (congrArg (fun q => Iso.hom q ≫ _) (pairCell_neg σ r _ i h (Mor.ofConfig d).2 X)).trans
      (reindex_atNumbering σ _ μ' ν hu _ _)
  rw [e, coordStep_app]
  refine (eqToHom_comp_app_valAt σ _ _ ν _ hp
    (eqToHom_valAt σ (ofConfig_compConfig _ d) μ' μ' (fun _ => rfl) rfl)).trans ?_
  change _ = ((numberedValAt σ μ X).hom ≫ (σ.value.cast (numbered_ofConfig
    (compConfig (DiscConfiguration.pair r) d) μ) rfl).hom) ≫
      ((wholeCocone σ).value.cast hd hX).hom
  simp [DiscValue.cast, DiscSystem.Value.cast]
  exact comp_eqToHom_three _ _ _ _ _ _

/-- In the disc of the forgotten disc, forgetting is that of the cocone. -/
theorem coordOps_unit (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) (X : Fin r → A)
    (hd : subConfig (compConfig (DiscConfiguration.drop r) d)
        (dropNumbering r (Mor.ofConfig d).index i ν) =
      compConfig (DiscConfiguration.drop s)
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)))
    (hX : (DiscTuple.addUnit A s).obj
        (fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1) =
      fun a => (DiscTuple.addUnit A r).obj X (firstNumbering r (Mor.ofConfig d).index i h ν a).1) :
    ((coordOps σ n).unitAt d X).hom i ≫
        (coordAt σ d (firstNumbering r (Mor.ofConfig d).index i h ν)
          ((DiscTuple.addUnit A r).obj X)).hom =
      (coordAt σ (compConfig (DiscConfiguration.drop r) d)
          (dropNumbering r (Mor.ofConfig d).index i ν) X).hom ≫
        ((wholeCocone σ).value.cast hd rfl).hom ≫
        ((wholeCocone σ).ops.unitAt (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν))
          fun a => X (dropNumbering r (Mor.ofConfig d).index i ν a).1).hom ≫
        ((wholeCocone σ).value.cast rfl hX).hom := by
  let ν₁ := firstNumbering r (Mor.ofConfig d).index i h ν
  let ν₂ := dropNumbering r (Mor.ofConfig d).index i ν
  let Y : Fin s → A := fun a => X (ν₂ a).1
  have e := unitAt_coordOps σ d X
  have hp : ((dropIso σ r).hom.app ⟨Mor.ofConfig d⟩).app X i =
      (numberedValAt σ (f := (dropMor r).comp (Mor.ofConfig d)) ν₂ X).hom ≫
        (σ.value.cast (compAt_drop r _ i h ν (Mor.ofConfig d).2) rfl).hom ≫
        (DiscValue.unitAt σ.unit (numbered ν₁ ((Mor.ofConfig d).2 i)) Y).hom ≫
        (σ.value.cast rfl hX).hom ≫ (numberedValAt σ ν₁ ((DiscTuple.addUnit A r).obj X)).inv := by
    refine (congrArg Iso.hom (dropCell_pos σ r _ i h ν (Mor.ofConfig d).2 X)).trans ?_
    rfl
  have hw : ((wholeCocone σ).ops.unitAt (subConfig d ν₁) Y).hom =
      (σ.value.cast (show (compConfig (DiscConfiguration.drop s) (subConfig d ν₁)).precomp whole =
          (DiscConfiguration.drop s).precomp ((subConfig d ν₁).precomp whole) from
        DiscEmbeddings.ext fun a z => congrArg (whole : DiscEmbeddings orientation 1).1
          (toFun_compConfig _ _ (a, z))) rfl).hom ≫
        (DiscValue.unitAt σ.unit ((subConfig d ν₁).precomp whole) Y).hom := by
    exact pullback_unitAt ((DiscSystem.disc orientation).orbitMap whole)
      ((DiscSystem.discEquivalence orientation).inverse.obj σ).ops _ _
  have op : ∀ {a a' : DiscEmbeddings orientation (s + 1)} (ha : a = a'),
      (DiscValue.unitAt σ.unit a Y).hom ≫
          (σ.value.cast rfl hX).hom ≫ (σ.value.cast ha rfl).hom =
        (σ.value.cast (congrArg (DiscConfiguration.drop s).precomp ha) rfl).hom ≫
          (DiscValue.unitAt σ.unit a' Y).hom ≫ (σ.value.cast rfl hX).hom := by
    rintro a a' rfl
    simp [DiscValue.cast]
    exact whisker_eq _ (Category.comp_id _)
  have key : ∀ {P Q R R₁ R₂ R₃ T T₀ U V V' W W' : E} (h₁ : P = Q) (v₂ : Q ⟶ T) (c : T ⟶ R)
      (o : R ⟶ R₁) (cX : R₁ ⟶ R₂) (v₁ : R₃ ≅ R₂) (cN : R₂ ⟶ U) (v₀ : P ⟶ T₀) (c₁ : T₀ ⟶ T)
      (c₀ : T₀ ⟶ V) (cd : V ⟶ V') (cw : V' ⟶ W) (cP : R ⟶ W) (o' : W ⟶ W') (cX' : W' ⟶ U),
      o ≫ cX ≫ cN = cP ≫ o' ≫ cX' → eqToHom h₁ ≫ v₂ = v₀ ≫ c₁ →
      c₁ ≫ c ≫ cP = c₀ ≫ cd ≫ cw →
        (eqToHom h₁ ≫ v₂ ≫ c ≫ o ≫ cX ≫ v₁.inv) ≫ v₁.hom ≫ cN =
          (v₀ ≫ c₀) ≫ cd ≫ (cw ≫ o') ≫ cX' := by
    intro P Q R R₁ R₂ R₃ T T₀ U V V' W W' h₁ v₂ c o cX v₁ cN v₀ c₁ c₀ cd cw cP o' cX' e₂ e₁ e₃
    simp only [Category.assoc, Iso.inv_hom_id_assoc, e₂, reassoc_of% e₁]
    rw [reassoc_of% e₃]
  rw [e, coordStep_app]
  have split : ∀ {a b c : Fin n → E} {Z : E} (h₁ : a = b) (f : b ⟶ c) (g : c i ⟶ Z),
      (eqToHom h₁ ≫ f) i ≫ g = (eqToHom (congrFun h₁ i) ≫ f i) ≫ g := by
    rintro a b c Z rfl f g
    simp
  refine (split _ _ _).trans ?_
  refine (congrArg (fun q => (_ ≫ q) ≫ _) hp).trans ?_
  refine Eq.trans ?_ (congrArg (fun q => _ ≫ _ ≫ q ≫ _) hw).symm
  refine key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (op (numbered_ofConfig d ν₁))
    (eqToHom_valAt σ (ofConfig_compConfig _ d) ν₂ ν₂ (fun _ => rfl) rfl) ?_
  simp [DiscValue.cast, DiscSystem.Value.cast]
  exact (eqToHom_three _ _ _).trans (eqToHom_three _ _ _).symm

/-- Away from the disc of the forgotten disc, forgetting is a cast. -/
theorem coordOps_unit_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : ¬(Mor.ofConfig d).index 0 = some i)
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1)
    (X : Fin r → A)
    (hd : subConfig (compConfig (DiscConfiguration.drop r) d) μ = subConfig d ν)
    (hX : (fun a => X (μ a).1) = fun a => (DiscTuple.addUnit A r).obj X (ν a).1) :
    ((coordOps σ n).unitAt d X).hom i ≫ (coordAt σ d ν ((DiscTuple.addUnit A r).obj X)).hom =
      (coordAt σ (compConfig (DiscConfiguration.drop r) d) μ X).hom ≫
        ((wholeCocone σ).value.cast hd hX).hom := by
  let μ' : Fin m ≃ Fibre (fun i => ((dropMor r).index i).bind (Mor.ofConfig d).index) i := μ
  have hu : ∀ a, dropEquiv r (Mor.ofConfig d).index i h (μ' a) = ν a := fun a =>
    Subtype.ext (hμ a)
  have e := unitAt_coordOps σ d X
  have hp : ((dropIso σ r).hom.app ⟨Mor.ofConfig d⟩).app X i ≫
      (numberedValAt σ ν ((DiscTuple.addUnit A r).obj X)).hom =
      (numberedValAt σ (f := (dropMor r).comp (Mor.ofConfig d)) μ' X).hom ≫ _ :=
    (congrArg (fun q => Iso.hom q ≫ _) (dropCell_neg σ r _ i h (Mor.ofConfig d).2 X)).trans
      (reindex_atNumbering σ _ μ' ν hu _ _)
  rw [e, coordStep_app]
  refine (eqToHom_comp_app_valAt σ _ _ ν _ hp
    (eqToHom_valAt σ (ofConfig_compConfig _ d) μ' μ' (fun _ => rfl) rfl)).trans ?_
  change _ = ((numberedValAt σ μ X).hom ≫ (σ.value.cast (numbered_ofConfig
    (compConfig (DiscConfiguration.drop r) d) μ) rfl).hom) ≫
      ((wholeCocone σ).value.cast hd hX).hom
  simp [DiscValue.cast, DiscSystem.Value.cast]
  exact comp_eqToHom_three _ _ _ _ _ _

/-- The discs at a changed numbering. -/
theorem subConfig_trans (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (π : Equiv.Perm (Fin m)) :
    subConfig d (π.trans ν) = compConfig (DiscConfiguration.relabel π) (subConfig d ν) := by
  refine DiscConfiguration.ext rfl ?_ ?_ <;> funext a <;>
    simp [subConfig, compConfig, DiscConfiguration.comp, DiscConfiguration.relabel]

/-- The discs after renumbering. -/
theorem subConfig_relabel (τ : Equiv.Perm (Fin r)) (d : DiscConfiguration r n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.relabel τ) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ∀ a, τ (μ a).1 = (ν a).1) :
    subConfig (compConfig (DiscConfiguration.relabel τ) d) μ = subConfig d ν :=
  subConfig_eq
    (fun a => by
      simp [compConfig, DiscConfiguration.comp, DiscConfiguration.relabel]
      exact congrArg d.centre (h a))
    fun a => by
      simp [compConfig, DiscConfiguration.comp, DiscConfiguration.relabel]
      exact congrArg d.scale (h a)

/-- The discs after splitting. -/
theorem subConfig_pair (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) :
    subConfig (compConfig (DiscConfiguration.pair r) d)
        (pairNumbering r (Mor.ofConfig d).index i h ν) =
      compConfig (DiscConfiguration.pair s)
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)) := by
  refine DiscConfiguration.ext (funext fun a => Subsingleton.elim _ _) ?_ ?_ <;> funext a <;>
    revert a <;> refine Fin.cases ?_ (Fin.cases ?_ fun a => ?_) <;> rfl

/-- The discs after forgetting. -/
theorem subConfig_drop (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (h : (Mor.ofConfig d).index 0 = some i)
    (ν : Fin s ≃ {j : Fin r // (Mor.ofConfig d).index j.succ = some i}) :
    subConfig (compConfig (DiscConfiguration.drop r) d)
        (dropNumbering r (Mor.ofConfig d).index i ν) =
      compConfig (DiscConfiguration.drop s)
        (subConfig d (firstNumbering r (Mor.ofConfig d).index i h ν)) := by
  refine DiscConfiguration.ext (funext fun a => Subsingleton.elim _ _) ?_ ?_ <;> funext a <;> rfl

/-- The discs away from the split disc. -/
theorem subConfig_pair_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.pair r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (h : ¬(Mor.ofConfig d).index 0 = some i)
    (hμ : ∀ a, (μ a).1 = (ν a).1.succ) :
    subConfig (compConfig (DiscConfiguration.pair r) d) μ = subConfig d ν := by
  have h₀ : ∀ a, ∃ j : Fin r, (ν a).1 = j.succ := fun a =>
    Fin.exists_succ_eq.2 (fun e => h (e ▸ (ν a).2)) |>.imp fun _ => Eq.symm
  refine subConfig_eq (fun a => ?_) fun a => ?_ <;> obtain ⟨j, hj⟩ := h₀ a <;> rw [hμ a, hj] <;>
    simp [compConfig, DiscConfiguration.comp, DiscConfiguration.pair]

/-- The discs away from the forgotten disc. -/
theorem subConfig_drop_of_ne (d : DiscConfiguration (r + 1) n) {i : Fin n}
    (μ : Fin m ≃ Fibre (Mor.ofConfig (compConfig (DiscConfiguration.drop r) d)).index i)
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (hμ : ∀ a, (μ a).1.succ = (ν a).1) :
    subConfig (compConfig (DiscConfiguration.drop r) d) μ = subConfig d ν :=
  subConfig_eq
    (fun a => by rw [← hμ a]; simp [compConfig, DiscConfiguration.comp, DiscConfiguration.drop])
    fun a => by rw [← hμ a]; simp [compConfig, DiscConfiguration.comp, DiscConfiguration.drop]

/-- A coordinate at a changed numbering, renumbered. -/
theorem coordAt_trans (d : DiscConfiguration r n) {i : Fin n}
    (ν : Fin m ≃ Fibre (Mor.ofConfig d).index i) (π : Equiv.Perm (Fin m)) (X : Fin r → A) :
    (coordAt σ d (π.trans ν) X).hom ≫
        ((wholeCocone σ).value.cast (subConfig_trans d ν π) rfl).hom ≫
          ((wholeCocone σ).ops.relabelAt π (subConfig d ν) fun a => X (ν a).1).hom =
      (coordAt σ d ν X).hom := by
  let Y : Fin m → A := fun a => X (ν a).1
  have hr : ((wholeCocone σ).ops.relabelAt π (subConfig d ν) Y).hom =
      (σ.value.cast (show (compConfig (DiscConfiguration.relabel π) (subConfig d ν)).precomp whole =
          (DiscConfiguration.relabel π).precomp ((subConfig d ν).precomp whole) from
        DiscEmbeddings.ext fun a z => congrArg (whole : DiscEmbeddings orientation 1).1
          (toFun_compConfig _ _ (a, z))) rfl).hom ≫
        (DiscValue.relabelAt (σ.relabel π) ((subConfig d ν).precomp whole) Y).hom := by
    exact pullback_relabelAt ((DiscSystem.disc orientation).orbitMap whole)
      ((DiscSystem.discEquivalence orientation).inverse.obj σ).ops _ _ _
  have ha : (atNumbering σ (π.trans ν) ((Mor.ofConfig d).2 i)
      fun j : Fibre (Mor.ofConfig d).index i => X j.1).hom =
      (σ.value.cast (relabel_precomp_eq_select π (numbered ν ((Mor.ofConfig d).2 i))).symm
        rfl).hom ≫
        (DiscValue.relabelAt (σ.relabel π) (numbered ν ((Mor.ofConfig d).2 i)) Y).hom ≫
          (atNumbering σ ν ((Mor.ofConfig d).2 i) fun j => X j.1).hom :=
    ((congrArg Iso.hom (renumber_atNumbering σ π ν _ _)).symm.trans
      (congrArg (fun q => (q ≪≫ _).hom) (renumber_eq_move σ π _ _))).trans (Category.assoc _ _ _)
  have op : ∀ {a a' : DiscEmbeddings orientation m} (e : a = a'),
      (DiscValue.relabelAt (σ.relabel π) a Y).hom ≫ (σ.value.cast e rfl).hom =
        (σ.value.cast (congrArg (DiscConfiguration.relabel π).precomp e) rfl).hom ≫
          (DiscValue.relabelAt (σ.relabel π) a' Y).hom := by
    rintro a a' rfl
    simp [DiscValue.cast]
  have key : ∀ {Z P Q R S U V W : E} (aν : R ≅ Z) (aπ : P ≅ Z) (c₀ : P ⟶ Q) (o : Q ⟶ R)
      (cν : R ⟶ S) (cπ : P ⟶ U) (cd : U ⟶ V) (cw : V ⟶ W) (o' : W ⟶ S) (cP : Q ⟶ W),
      aπ.hom = c₀ ≫ o ≫ aν.hom → o ≫ cν = cP ≫ o' →
      c₀ ≫ cP = cπ ≫ cd ≫ cw → (aπ.inv ≫ cπ) ≫ cd ≫ cw ≫ o' = aν.inv ≫ cν := by
    intro Z P Q R S U V W aν aπ c₀ o cν cπ cd cw o' cP h₁ h₂ h₃
    rw [Category.assoc, Iso.inv_comp_eq, ← reassoc_of% h₃, ← h₂, h₁]
    simp
  refine (congrArg (fun q => _ ≫ _ ≫ q) hr).trans ?_
  refine key _ _ _ _ _ _ _ _ _ _ ha (op (numbered_ofConfig d ν)) ?_
  simp [DiscValue.cast, DiscSystem.Value.cast]
  apply eqToHom_two_three
  · exact congrArg (fun e => σ.value.obj e fun a => X (ν (π a)).1) (numbered_ofConfig d _)
  · exact congrArg (fun c => (wholeCocone σ).value.obj c fun a => X (ν (π a)).1)
      (subConfig_trans d ν π)

end FactorizationHomology.Bridge.HalfPlane

end
