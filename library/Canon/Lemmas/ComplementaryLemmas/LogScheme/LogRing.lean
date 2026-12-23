import Canon.AlgebraicGeometry.LogScheme.Basic
import Mathlib.Topology.Sheaves.PUnit

/-!
# One-point log schemes

A log structure on a scheme with one point is a monoid over its ring with the same units: a log
ring. This file builds the log scheme of such a log ring, describes the morphisms to it, and shows
when a morphism between two of them is strict.
-/

universe u

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry

namespace ComplementaryLemmas

/-- A log ring: a monoid over the multiplicative monoid of a ring, with the same units. -/
structure LogRing where
  ring : CommRingCat.{u}
  monoid : CommMonCat.{u}
  α : monoid →* ring
  bijOn_units : Set.BijOn α {p | IsUnit (α p)} {r | IsUnit r}

/-- A map of log rings: compatible maps of rings and of monoids. -/
structure LogRing.Hom (A B : LogRing.{u}) where
  ring : A.ring ⟶ B.ring
  monoid : A.monoid →* B.monoid
  comm : ∀ p, B.α (monoid p) = ring (A.α p)

namespace LogRing

section Sections

variable (R : CommRingCat.{u})

/-- The restriction of a global function on `Spec R` to an open set. -/
noncomputable def toOpen (U : (Spec R).Opens) : R →+* Γ(Spec R, U) :=
  ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op).hom

/-- Restricting a global function in two steps is restricting it once. -/
lemma map_toOpen {U V : (Spec R).Opens} (i : V ⟶ U) (r : R) :
    (Spec R).presheaf.map i.op (toOpen R U r) = toOpen R V r :=
  (ConcreteCategory.congr_hom ((Spec R).presheaf.map_comp (homOfLE le_top).op i.op) _).symm

/-- Over the whole spectrum, `toOpen` is the isomorphism of the ring with the global functions. -/
lemma toOpen_top (r : R) : toOpen R ⊤ r = (Scheme.ΓSpecIso R).inv r :=
  ConcreteCategory.congr_hom ((Spec R).presheaf.map_id (op ⊤)) _

/-- On a one-point spectrum every nonempty open set has the same functions as the ring. -/
lemma toOpen_bijective [Subsingleton (Spec R)] {U : (Spec R).Opens} (x : U) :
    Function.Bijective (toOpen R U) := by
  obtain rfl : U = ⊤ := top_le_iff.mp fun y _ ↦ Subsingleton.elim x.1 y ▸ x.2
  rw [show ⇑(toOpen R ⊤) = (Scheme.ΓSpecIso R).inv from funext (toOpen_top R)]
  exact ConcreteCategory.bijective_of_isIso _

variable {R} in
/-- The map of spectra given by `φ` acts on the restricted global functions by `φ`. -/
lemma map_app_toOpen {R' : CommRingCat.{u}} (φ : R ⟶ R') (U : (Spec R).Opens) (r : R) :
    (Spec.map φ).app U (toOpen R U r) = toOpen R' (Spec.map φ ⁻¹ᵁ U) (φ r) :=
  (ConcreteCategory.congr_hom ((Spec.map φ).naturality (homOfLE le_top : U ⟶ ⊤).op) _).trans
    (congrArg ((Spec R').presheaf.map (homOfLE le_top).op)
      (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) r).symm)

end Sections

variable (A B : LogRing.{u})

/-- The functions on `U` together with an element of the monoid over them at each point of `U`. -/
def sections (U : (Spec A.ring).Opens) : Submonoid (Γ(Spec A.ring, U) × (U → A.monoid)) where
  carrier := {s | ∀ x, toOpen A.ring U (A.α (s.2 x)) = s.1}
  one_mem' _ := by simp
  mul_mem' hs ht x := by simp [hs x, ht x]

/-- The presheaf of monoids `A.sections`. -/
noncomputable def presheaf : TopCat.Presheaf CommMonCat.{u} (Spec A.ring).carrier where
  obj U := .of (A.sections U.unop)
  map i := CommMonCat.ofHom
    { toFun s := ⟨((Spec A.ring).presheaf.map i s.1.1, fun x ↦ s.1.2 ⟨x.1, i.unop.le x.2⟩),
        fun x ↦ by
          rw [← s.2 ⟨x.1, i.unop.le x.2⟩]
          exact (map_toOpen A.ring i.unop _).symm⟩
      map_one' := Subtype.ext (Prod.ext (map_one _) rfl)
      map_mul' s t := Subtype.ext (Prod.ext (map_mul _ s.1.1 t.1.1) rfl) }
  map_id U := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom ((Spec A.ring).presheaf.map_id U) s.1.1) rfl
  map_comp i j := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ Subtype.ext <| Prod.ext
    (ConcreteCategory.congr_hom ((Spec A.ring).presheaf.map_comp i j) s.1.1) rfl

/-- The spectrum of a log ring with one point. -/
noncomputable def spec [Subsingleton (Spec A.ring)] : LogScheme.{u} where
  toScheme := Spec A.ring
  logStructure :=
    { monoid := A.presheaf
      isSheaf := by
        refine TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete
          (IndiscreteTopology.eq_top _) _ ?_
        have : Subsingleton (A.sections ⊥) := ⟨fun s t ↦ Subtype.ext (Prod.ext
          (Subsingleton.elim _ _) (funext fun x ↦ x.2.elim))⟩
        exact IsTerminal.ofUniqueHom (fun _ ↦ CommMonCat.ofHom 1) fun _ _ ↦
          CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ Subsingleton.elim (α := A.sections ⊥) _ _)
      α := { app U := CommMonCat.ofHom ((MonoidHom.fst _ _).comp (A.sections U.unop).subtype)
             naturality _ _ _ := rfl }
      isLogStructure U := by
        have key (x : U.unop) {r : A.ring} : IsUnit (toOpen A.ring U.unop r) → IsUnit r :=
          (MulEquiv.isUnit_map (RingEquiv.ofBijective _ (toOpen_bijective A.ring x))).mp
        refine ⟨fun _ h ↦ h, fun s hs t ht hst ↦ Subtype.ext (Prod.ext hst (funext fun x ↦ ?_)),
          fun a ha ↦ ?_⟩
        · refine A.bijOn_units.injOn (key x ((s.2 x).symm ▸ hs)) (key x ((t.2 x).symm ▸ ht))
            ((toOpen_bijective A.ring x).1 ?_)
          rw [s.2, t.2]
          exact hst
        · have H (x : U.unop) : ∃ p, toOpen A.ring U.unop (A.α p) = a := by
            obtain ⟨r, rfl⟩ := (toOpen_bijective A.ring x).2 a
            obtain ⟨p, -, hp⟩ := A.bijOn_units.surjOn (key x ha)
            exact ⟨p, congrArg _ hp⟩
          exact ⟨⟨(a, fun x ↦ (H x).choose), fun x ↦ (H x).choose_spec⟩, ha, rfl⟩ }

variable {A B} [Subsingleton (Spec A.ring)] [Subsingleton (Spec B.ring)]

/-- The morphism of spectra given by a map of log rings. -/
noncomputable def specMap (f : A.Hom B) : B.spec.Hom A.spec where
  base := Spec.map f.ring
  logMap :=
    { hom :=
        { app U := CommMonCat.ofHom
            { toFun s := ⟨((Spec.map f.ring).app U.unop s.1.1,
                fun x ↦ f.monoid (s.1.2 ⟨Spec.map f.ring x.1, x.2⟩)), fun x ↦ by
                  rw [f.comm, ← s.2 ⟨Spec.map f.ring x.1, x.2⟩]
                  exact (map_app_toOpen f.ring _ _).symm⟩
              map_one' := Subtype.ext (Prod.ext (map_one _) (funext fun _ ↦ map_one f.monoid))
              map_mul' s t := Subtype.ext (Prod.ext (map_mul _ s.1.1 t.1.1)
                (funext fun _ ↦ map_mul f.monoid _ _)) }
          naturality _ _ i := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ Subtype.ext <| Prod.ext
            (ConcreteCategory.congr_hom ((Spec.map f.ring).naturality i) s.1.1) rfl }
      comm _ _ := rfl }

/-- The global section of the log structure given by an element of the monoid. -/
noncomputable def global (A : LogRing.{u}) [Subsingleton (Spec A.ring)] :
    A.monoid →* A.spec.logStructure.monoid.obj (op ⊤) :=
  (((toOpen A.ring ⊤).toMonoidHom.comp A.α).prod (MonoidHom.pi fun _ ↦ MonoidHom.id _)).codRestrict
    (A.sections ⊤) fun _ _ ↦ rfl

section Maps

variable {T : Scheme.{u}} {L : T.LogStructure}

/-- A log structure has only one section over the preimage of an empty open set. -/
lemma subsingleton_sections (L : T.LogStructure) {R : CommRingCat.{u}} (g : T ⟶ Spec R)
    {U : (Spec R).Opens} (hU : IsEmpty U) : Subsingleton (L.monoid.obj (op (g ⁻¹ᵁ U))) := by
  obtain rfl : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (hU.false ⟨x, hx⟩).elim
  have h := (TopCat.Sheaf.isTerminalOfEmpty ⟨L.monoid, L.isSheaf⟩).hom_ext (𝟙 _)
    (CommMonCat.ofHom 1)
  exact ⟨fun a b ↦ (ConcreteCategory.congr_hom h a).trans (ConcreteCategory.congr_hom h b).symm⟩

open scoped Classical in
/-- The map on sections over `U` with given values at the elements of the monoid. -/
noncomputable def sectionsMap (A : LogRing.{u}) (g : T ⟶ Spec A.ring)
    (q : A.monoid →* L.monoid.obj (op ⊤)) (U : (Spec A.ring).Opens) :
    A.sections U →* L.monoid.obj (op (g ⁻¹ᵁ U)) :=
  if h : Nonempty U then
    (L.monoid.map (homOfLE le_top).op).hom.comp (q.comp ((Pi.evalMonoidHom _ h.some).comp
      ((MonoidHom.snd _ _).comp (A.sections U).subtype)))
  else 1

variable {A : LogRing.{u}} [Subsingleton (Spec A.ring)] {g : T ⟶ Spec A.ring}
  {q : A.monoid →* L.monoid.obj (op ⊤)}

/-- `sectionsMap` sends a section to the value at its element of the monoid at any point. -/
lemma sectionsMap_apply {U : (Spec A.ring).Opens} (x : U) (s : A.sections U) :
    sectionsMap A g q U s = L.monoid.map (homOfLE le_top).op (q (s.1.2 x)) := by
  have h : Nonempty U := ⟨x⟩
  obtain rfl : h.some = x := Subtype.ext (Subsingleton.elim _ _)
  rw [sectionsMap, dif_pos h]
  rfl

/-- The log map to the spectrum of a log ring with given values at the elements of the monoid. -/
noncomputable def ofGlobal
    (hq : ∀ p, (L.α.app (op ⊤)).hom (q p) = g.appTop (toOpen A.ring ⊤ (A.α p))) :
    Scheme.Hom.LogMap g L A.spec.logStructure where
  hom :=
    { app U := CommMonCat.ofHom (sectionsMap A g q U.unop)
      naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun s ↦ by
        obtain h | ⟨⟨x⟩⟩ := isEmpty_or_nonempty V.unop
        · exact (subsingleton_sections L g h).elim _ _
        · refine (sectionsMap_apply x _).trans ?_
          refine (ConcreteCategory.congr_hom (L.monoid.map_comp (homOfLE le_top).op
            ((Opens.map g.base).op.map i)) _).trans ?_
          exact congrArg (L.monoid.map ((Opens.map g.base).op.map i))
            (sectionsMap_apply (U := U.unop) ⟨x.1, i.unop.le x.2⟩ s).symm }
  comm U s := by
    obtain h | ⟨⟨x⟩⟩ := isEmpty_or_nonempty U
    · obtain rfl : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h.false ⟨x, hx⟩).elim
      exact Subsingleton.elim (α := Γ(T, ⊥)) _ _
    · refine (congrArg _ (sectionsMap_apply x s)).trans ?_
      refine (ConcreteCategory.congr_hom (L.α.naturality _) _).trans ?_
      refine (congrArg (T.presheaf.map _) (hq _)).trans ?_
      exact (ConcreteCategory.congr_hom (g.naturality (homOfLE le_top : U ⟶ ⊤).op) _).symm.trans
        (congrArg (g.app U) ((map_toOpen A.ring _ _).trans (s.2 x)))

/-- The log map `ofGlobal` has the prescribed values. -/
lemma ofGlobal_global
    (hq : ∀ p, (L.α.app (op ⊤)).hom (q p) = g.appTop (toOpen A.ring ⊤ (A.α p))) (p : A.monoid) :
    (ofGlobal hq).hom.app (op ⊤) (A.global p) = q p := by
  obtain h | ⟨⟨x⟩⟩ := isEmpty_or_nonempty (⊤ : (Spec A.ring).Opens)
  · exact (subsingleton_sections L g h).elim _ _
  · exact (sectionsMap_apply x _).trans (ConcreteCategory.congr_hom (L.monoid.map_id (op ⊤)) _)

/-- A map from the monoid sheaf of a one-point spectrum is determined by its values at the global
sections given by the elements of the monoid. -/
lemma natTrans_ext {F : TopCat.Presheaf CommMonCat.{u} (Spec A.ring).carrier}
    (hF : ∀ U : (Spec A.ring).Opens, IsEmpty U → Subsingleton (F.obj (op U)))
    {φ φ' : A.spec.logStructure.monoid ⟶ F}
    (h : ∀ p, φ.app (op ⊤) (A.global p) = φ'.app (op ⊤) (A.global p)) : φ = φ' := by
  refine NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun s ↦ ?_))
  obtain hU | ⟨⟨x⟩⟩ := isEmpty_or_nonempty U.unop
  · exact (hF _ hU).elim _ _
  · obtain rfl : U = op ⊤ := congrArg op
      (top_le_iff.mp fun y _ ↦ Subsingleton.elim (α := Spec A.ring) x.1 y ▸ x.2)
    have hs : s = A.global (s.1.2 x) := Subtype.ext (Prod.ext (s.2 x).symm (funext fun y ↦
      congrArg s.1.2 (Subtype.ext (Subsingleton.elim (α := Spec A.ring) _ _))))
    rw [hs]
    exact h _

/-- The values of a morphism to the spectrum of a log ring at the elements of the monoid. -/
noncomputable def values {T : LogScheme.{u}} (f : T.Hom A.spec) :
    A.monoid →* T.logStructure.monoid.obj (op ⊤) :=
  (f.logMap.hom.app (op ⊤)).hom.comp A.global

/-- A morphism to a one-point spectrum is determined by its morphism of schemes and its values. -/
lemma hom_ext {T : LogScheme.{u}} {f f' : T.Hom A.spec} (h : f.base = f'.base)
    (h' : values f = values f') : f = f' := by
  obtain ⟨g, φ⟩ := f
  obtain ⟨g', φ'⟩ := f'
  obtain rfl : g = g' := h
  obtain ⟨φ, _⟩ := φ
  obtain ⟨φ', _⟩ := φ'
  obtain rfl : φ = φ' := natTrans_ext (fun _ ↦ subsingleton_sections _ g) (DFunLike.congr_fun h')
  rfl

/-- The log map of `specMap f` sends the global section of `p` to that of `f p`. -/
lemma specMap_global (f : A.Hom B) (p : A.monoid) :
    (specMap f).logMap.hom.app (op ⊤) (A.global p) = B.global (f.monoid p) :=
  Subtype.ext (Prod.ext ((map_app_toOpen f.ring ⊤ _).trans (congrArg _ (f.comm p).symm)) rfl)

/-- The values of a morphism composed with `specMap f` are its values at the images under `f`. -/
lemma values_comp_specMap {T : LogScheme.{u}} (g : T.Hom B.spec) (f : A.Hom B) :
    values (g.comp (specMap f)) = (values g).comp f.monoid :=
  MonoidHom.ext fun p ↦ congrArg (g.logMap.hom.app (op ⊤)) (specMap_global f p)

/-- A commutative square of log rings gives one of spectra. -/
lemma comp_specMap_eq {C D : LogRing.{u}} [Subsingleton (Spec C.ring)] [Subsingleton (Spec D.ring)]
    {f : A.Hom B} {g : B.Hom D} {f' : A.Hom C} {g' : C.Hom D}
    (h : f.ring ≫ g.ring = f'.ring ≫ g'.ring)
    (h' : ∀ p, g.monoid (f.monoid p) = g'.monoid (f'.monoid p)) :
    (specMap g).comp (specMap f) = (specMap g').comp (specMap f') := by
  refine hom_ext ((Spec.map_comp _ _).symm.trans ((congrArg Spec.map h).trans (Spec.map_comp _ _)))
    (MonoidHom.ext fun p ↦ ?_)
  rw [values_comp_specMap, values_comp_specMap]
  exact (specMap_global g _).trans ((congrArg D.global (h' p)).trans (specMap_global g' _).symm)

/-- A morphism of spectra is strict if the map of monoids is surjective and its fibres are the
orbits of the units over `1`. -/
lemma isStrict_specMap (f : A.Hom B) (hs : Function.Surjective f.monoid)
    (hk : ∀ p q, f.monoid p = f.monoid q → ∃ u, f.ring (A.α u) = 1 ∧ p = u * q) :
    (specMap f).logMap.IsStrict := by
  intro (L : (Spec B.ring).LogStructure) ψ
  let v : A.monoid →* L.monoid.obj (op ⊤) := (ψ.hom.app (op ⊤)).hom.comp A.global
  have hv (p : A.monoid) : (L.α.app (op ⊤)).hom (v p) = toOpen B.ring ⊤ (f.ring (A.α p)) :=
    (ψ.comm ⊤ (A.global p)).trans (map_app_toOpen f.ring ⊤ _)
  have hv1 (u : A.monoid) (hu : f.ring (A.α u) = 1) : v u = 1 := by
    have h1 := hv u
    rw [hu, map_one] at h1
    exact (L.isLogStructure (op ⊤)).injOn (show IsUnit _ from h1 ▸ isUnit_one)
      (show IsUnit _ from map_one (L.α.app (op ⊤)).hom ▸ isUnit_one) (h1.trans (map_one _).symm)
  have key {p p' : A.monoid} (h : f.monoid p = f.monoid p') : v p = v p' := by
    obtain ⟨u, hu, rfl⟩ := hk p p' h
    rw [map_mul, hv1 u hu, one_mul]
  let q : B.monoid →* L.monoid.obj (op ⊤) :=
    { toFun b := v (hs b).choose
      map_one' := (key ((hs 1).choose_spec.trans (map_one f.monoid).symm)).trans (map_one v)
      map_mul' a b := (key ((hs _).choose_spec.trans ((congrArg₂ _ (hs a).choose_spec.symm
        (hs b).choose_spec.symm).trans (map_mul f.monoid _ _).symm))).trans (map_mul v _ _) }
  have hq (p : A.monoid) : q (f.monoid p) = v p := key (hs _).choose_spec
  obtain ⟨χ, hχ⟩ : ∃ χ : Scheme.Hom.LogMap (𝟙 (Spec B.ring)) L B.spec.logStructure,
      ∀ b, χ.hom.app (op ⊤) (B.global b) = q b := by
    refine ⟨ofGlobal fun b ↦ ?_, ofGlobal_global _⟩
    obtain ⟨p, rfl⟩ := hs b
    exact (congrArg _ (hq p)).trans ((hv p).trans (congrArg (toOpen B.ring ⊤) (f.comm p).symm))
  refine ⟨⟨χ.hom, NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext (MonoidHom.ext fun m ↦
    χ.comm U.unop m))⟩, natTrans_ext (fun _ ↦ subsingleton_sections L _) fun p ↦ ?_, fun χ' h ↦ ?_⟩
  · exact (hq p).symm.trans ((hχ _).symm.trans
      (congrArg (χ.hom.app (op ⊤)) (specMap_global f p).symm))
  · obtain ⟨χ', _⟩ := χ'
    suffices χ' = χ.hom by subst this; rfl
    refine natTrans_ext (fun _ ↦ subsingleton_sections L (𝟙 _)) fun b ↦ ?_
    obtain ⟨p, rfl⟩ := hs b
    refine Eq.trans ?_ ((hq p).symm.trans (hχ _).symm)
    exact (congrArg (χ'.app (op ⊤)) (specMap_global f p)).symm.trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⊤)) (A.global p)).symm

end Maps

/-- The log ring of a chart `N → R` which sends only `1` to a unit: the monoid is `Rˣ × N`. -/
noncomputable def ofChart {R : Type u} [CommRing R] {N : Type} [CommMonoid N] (β : N →* R)
    (hβ : ∀ n, IsUnit (β n) → n = 1) : LogRing.{u} where
  ring := .of R
  monoid := .of (Rˣ × N)
  α := (Units.coeHom R).coprod β
  bijOn_units := by
    refine ⟨fun _ h ↦ h, ?_, fun r hr ↦ ⟨(hr.unit, 1), by simp, by simp⟩⟩
    rintro ⟨u, n⟩ hp ⟨v, m⟩ hq hpq
    obtain rfl : n = 1 := hβ _ (isUnit_of_mul_isUnit_right hp)
    obtain rfl : m = 1 := hβ _ (isUnit_of_mul_isUnit_right hq)
    exact Prod.ext (Units.ext (by simpa using hpq)) rfl

end LogRing

end ComplementaryLemmas
