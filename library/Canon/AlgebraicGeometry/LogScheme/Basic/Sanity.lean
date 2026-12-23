import Canon.AlgebraicGeometry.LogScheme.Basic
import Canon.Lemmas.ComplementaryLemmas.LogScheme.CuspLift
import Canon.Lemmas.ComplementaryLemmas.LogScheme.NotFine
import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.Stalk
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Sheaves.PUnit

universe u

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

namespace Scheme

/-- For a log structure, `α⁻¹(𝒪_X^×) = M^×`: a section whose image under `α` is a unit is a unit. -/
theorem LogStructure.isUnit_of_isUnit_α {X : Scheme.{u}} (L : X.LogStructure) {U : X.Opensᵒᵖ}
    (m : L.monoid.obj U) (hm : IsUnit ((L.α.app U).hom m)) : IsUnit m := by
  obtain ⟨-, hinj, hsurj⟩ := L.isLogStructure U
  obtain ⟨m', -, hm'⟩ := hsurj (show (↑hm.unit⁻¹ : _) ∈ {a | IsUnit a} from Units.isUnit _)
  have key : (L.α.app U).hom (m * m') = (L.α.app U).hom 1 := by
    rw [map_mul, map_one, hm', IsUnit.mul_val_inv]
  have h1 : IsUnit ((L.α.app U).hom 1) := by rw [map_one]; exact isUnit_one
  have h2 : IsUnit ((L.α.app U).hom (m * m')) := by rw [key]; exact h1
  exact IsUnit.of_mul_eq_one m' (@hinj (m * m') h2 1 h1 key)

/-- The units sheaf `𝒪_X^×` with the structure map sending everything to `1`. -/
def constOnePreLog (X : Scheme.{u}) : X.PreLogStructure where
  monoid := X.canonicalLogMonoid 1
  isSheaf := (X.canonicalLogStructure 1).isSheaf
  α := { app _ := CommMonCat.ofHom 1
         naturality _ _ i := CommMonCat.hom_ext
           (MonoidHom.ext fun _ ↦ (map_one (X.presheaf.map i).hom).symm) }

/-- `𝒪^× → 𝒪`, `u ↦ 1`, on `Spec ℤ` is not a log structure (`-1` and `1` both map to `1`). -/
theorem not_isLogStructure_constOnePreLog : ¬ (constOnePreLog (Spec (.of ℤ))).IsLogStructure := by
  intro h
  obtain ⟨-, hinj, -⟩ := h (op ⊤)
  have hmem : (-1 : Γ(Spec (.of ℤ), ⊤)) ∈ (Spec (.of ℤ)).canonicalLogSubmonoid 1 ⊤ := by
    change (⊤ : (Spec (.of ℤ)).Opens) ⊓ _ ≤ _
    rw [(Spec (.of ℤ)).basicOpen_of_isUnit (f := (-1 : Γ(Spec (.of ℤ), ⊤))) isUnit_one.neg]
    exact inf_le_left
  have := congrArg Subtype.val (@hinj ⟨-1, hmem⟩ isUnit_one ⟨1, Submonoid.one_mem _⟩ isUnit_one rfl)
  have := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom this
  simp at this

/-- For `p = 1` the canonical log structure is trivial: every section of `M` maps to a unit. -/
theorem canonicalLogStructure_one_isUnit (X : Scheme.{u}) (U : X.Opens)
    (m : (X.canonicalLogStructure 1).monoid.obj (op U)) :
    IsUnit ((X.canonicalLogStructure 1).α.app (op U) m : Γ(X, U)) := by
  have hm : U ⊓ X.basicOpen ((1 : ℕ) : Γ(X, ⊤)) ≤ X.basicOpen m.1 := m.2
  rw [Nat.cast_one, basicOpen_one, inf_top_eq] at hm
  exact X.toRingedSpace.isUnit_of_isUnit_germ U m.1 fun x hx ↦ (X.mem_basicOpen m.1 x hx).mp (hm hx)

/-- On `Spec ℤ` with `p = 2`, the section `2` lies in `M = X_log` but is not a unit. -/
theorem canonicalLogStructure_two_not_trivial :
    ∃ m : ((Spec (.of ℤ)).canonicalLogStructure 2).monoid.obj (op ⊤),
      ¬ IsUnit (((Spec (.of ℤ)).canonicalLogStructure 2).α.app (op ⊤) m : Γ(Spec (.of ℤ), ⊤)) := by
  refine ⟨⟨((2 : ℕ) : Γ(Spec (.of ℤ), ⊤)), fun x hx ↦ hx.2⟩, fun h ↦ ?_⟩
  have h' : IsUnit ((2 : ℕ) : Γ(Spec (.of ℤ), ⊤)) := h
  have := h'.map (Scheme.ΓSpecIso (.of ℤ)).hom.hom
  rw [map_natCast] at this
  simp [Int.isUnit_iff] at this

/-- On `Spec ℤ` with `p = 2`, `0 ∉ X_log(Spec ℤ)`: `0` is not invertible on `D(2) ≠ ∅`. -/
theorem canonicalLogStructure_two_ne_zero
    (m : ((Spec (.of ℤ)).canonicalLogStructure 2).monoid.obj (op ⊤)) :
    (((Spec (.of ℤ)).canonicalLogStructure 2).α.app (op ⊤) m) ≠ (0 : Γ(Spec (.of ℤ), ⊤)) := by
  intro hm
  have h : ⊤ ⊓ (Spec (.of ℤ)).basicOpen ((2 : ℕ) : Γ(Spec (.of ℤ), ⊤)) ≤
      (Spec (.of ℤ)).basicOpen m.1 := m.2
  have hm' : m.1 = 0 := hm
  rw [hm', basicOpen_zero, top_inf_eq, le_bot_iff, basicOpen_eq_bot_iff] at h
  have := congrArg (Scheme.ΓSpecIso (.of ℤ)).hom.hom h
  rw [map_natCast, map_zero] at this
  exact absurd (this : ((2 : ℕ) : ℤ) = 0) (by norm_num)

/-- The identity log map of a log structure. -/
def idLogMap {X : Scheme.{u}} (L : X.LogStructure) : Hom.LogMap (𝟙 X) L L :=
  ⟨𝟙 L.monoid, fun _ _ ↦ rfl⟩

/-- The identity log map is strict. -/
theorem idLogMap_isStrict {X : Scheme.{u}} (L : X.LogStructure) : (idLogMap L).IsStrict := by
  intro L' ψ
  refine ⟨⟨ψ.hom, NatTrans.ext (funext fun U ↦ CommMonCat.hom_ext
    (MonoidHom.ext fun m ↦ ψ.comm U.unop m))⟩,
    (Category.id_comp _).symm, fun χ h ↦ ?_⟩
  obtain ⟨hom, comm⟩ := χ
  have h' : hom = ψ.hom := (Category.id_comp _).symm.trans h.symm
  subst h'
  rfl

/-- Strict log maps over the same `f` to the same target have isomorphic sources: the log structure
`f*M_Y` (in particular `X_log,k`) is unique up to isomorphism. -/
theorem Hom.LogMap.IsStrict.iso {X Y : Scheme.{u}} {f : X ⟶ Y} {L₁ L₂ : X.LogStructure}
    {LY : Y.LogStructure} {φ₁ : Hom.LogMap f L₁ LY} {φ₂ : Hom.LogMap f L₂ LY}
    (h₁ : φ₁.IsStrict) (h₂ : φ₂.IsStrict) :
    ∃ (χ : L₁.Hom L₂) (χ' : L₂.Hom L₁), χ.hom ≫ χ'.hom = 𝟙 _ ∧ χ'.hom ≫ χ.hom = 𝟙 _ := by
  obtain ⟨χ, hχ, -⟩ := h₁ L₂ φ₂
  obtain ⟨χ', hχ', -⟩ := h₂ L₁ φ₁
  refine ⟨χ, χ', ?_, ?_⟩
  · have := (h₁ L₁ φ₁).unique (y₁ := ⟨χ.hom ≫ χ'.hom, by rw [Category.assoc, χ'.comm, χ.comm]⟩)
      (y₂ := ⟨𝟙 _, Category.id_comp _⟩) (by
        change φ₁.hom = φ₁.hom ≫ (TopCat.Presheaf.pushforward _ f.base).map (χ.hom ≫ χ'.hom)
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hχ, ← hχ'])
      (by
        change φ₁.hom = φ₁.hom ≫ (TopCat.Presheaf.pushforward _ f.base).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.comp_id])
    exact congrArg LogStructure.Hom.hom this
  · have := (h₂ L₂ φ₂).unique (y₁ := ⟨χ'.hom ≫ χ.hom, by rw [Category.assoc, χ.comm, χ'.comm]⟩)
      (y₂ := ⟨𝟙 _, Category.id_comp _⟩) (by
        change φ₂.hom = φ₂.hom ≫ (TopCat.Presheaf.pushforward _ f.base).map (χ'.hom ≫ χ.hom)
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hχ', ← hχ])
      (by
        change φ₂.hom = φ₂.hom ≫ (TopCat.Presheaf.pushforward _ f.base).map (𝟙 _)
        rw [CategoryTheory.Functor.map_id, Category.comp_id])
    exact congrArg LogStructure.Hom.hom this

/-- The inclusion `𝒪_X^× ⊆ X_log`, a log map `(X, X_log) → (X, 𝒪_X^×)` over `𝟙 X`. -/
def trivialToCanonical (X : Scheme.{u}) (p : ℕ) :
    Hom.LogMap (𝟙 X) (X.canonicalLogStructure p) (X.canonicalLogStructure 1) where
  hom := { app U := CommMonCat.ofHom (Submonoid.inclusion fun a ha x hx ↦
      ha ⟨hx.1, by rw [Nat.cast_one, basicOpen_one]; trivial⟩)
           naturality _ _ _ := rfl }
  comm _ _ := rfl

/-- Non-instance: on `Spec ℤ`, `X_log` (`p = 2`) is not the pullback of the trivial log structure
along the identity, i.e. the inclusion of `𝒪^×` into `X_log` is not strict. -/
theorem not_isStrict_trivialToCanonical : ¬ (trivialToCanonical (Spec (.of ℤ)) 2).IsStrict := by
  intro h
  obtain ⟨χ, -, -⟩ := h _ (idLogMap _)
  obtain ⟨m, hm⟩ := canonicalLogStructure_two_not_trivial
  apply hm
  have hc := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app (op ⊤)) χ.comm) m
  change (_ : Γ(Spec (.of ℤ), ⊤)) = _ at hc
  rw [← hc]
  exact canonicalLogStructure_one_isUnit _ ⊤ _

/-- For a log structure, the inverse of `α` on units, as a monoid hom `𝒪(V)^× → M(V)`. -/
noncomputable def LogStructure.unitLift {X : Scheme.{u}} (L : X.LogStructure) (V : X.Opens) :
    Γ(X, V)ˣ →* L.monoid.obj (op V) :=
  have H := fun u : Γ(X, V)ˣ ↦ (L.isLogStructure (op V)).surjOn
    (u.isUnit : IsUnit (u : Γ(X, V)))
  { toFun u := (H u).choose
    map_one' := by
      have h1 := (H 1).choose_spec
      refine (L.isLogStructure (op V)).injOn h1.1 (show IsUnit _ by rw [map_one]; exact isUnit_one)
        ?_
      rw [h1.2, map_one, Units.val_one]
    map_mul' a b := by
      have ha := (H a).choose_spec
      have hb := (H b).choose_spec
      have hab := (H (a * b)).choose_spec
      refine (L.isLogStructure (op V)).injOn hab.1
        (show IsUnit _ by rw [map_mul, ha.2, hb.2]; exact (a * b).isUnit) ?_
      rw [hab.2, map_mul, ha.2, hb.2, Units.val_mul] }

/-- `α ∘ unitLift` is the inclusion of units. -/
lemma LogStructure.α_unitLift {X : Scheme.{u}} (L : X.LogStructure) (V : X.Opens)
    (w : Γ(X, V)ˣ) : (L.α.app (op V)).hom (L.unitLift V w) = (w : Γ(X, V)) :=
  ((L.isLogStructure (op V)).surjOn (w.isUnit : IsUnit (w : Γ(X, V)))).choose_spec.2

/-- A section whose image under `α` is the unit `w` is `unitLift w`. -/
lemma LogStructure.eq_unitLift {X : Scheme.{u}} (L : X.LogStructure) {V : X.Opens}
    {w : Γ(X, V)ˣ} {m : L.monoid.obj (op V)} (hm : (L.α.app (op V)).hom m = (w : Γ(X, V))) :
    m = L.unitLift V w :=
  (L.isLogStructure (op V)).injOn (show IsUnit _ by rw [hm]; exact w.isUnit)
    (show IsUnit _ by rw [L.α_unitLift]; exact w.isUnit) (hm.trans (L.α_unitLift V w).symm)

/-- The sections of the trivial log structure (`p = 1`) as units of `𝒪_X`. -/
noncomputable def trivialLogUnits (X : Scheme.{u}) (U : X.Opens) :
    X.canonicalLogSubmonoid 1 U →* Γ(X, U)ˣ :=
  IsUnit.liftRight (X.canonicalLogSubmonoid 1 U).subtype
    fun m ↦ canonicalLogStructure_one_isUnit X U m

/-- The log map into the trivial log structure over `f`, `u ↦ α⁻¹(f♯ u)`. -/
noncomputable def Hom.toTrivialLogMap {X Y : Scheme.{u}} (f : X ⟶ Y) (L : X.LogStructure) :
    Hom.LogMap f L (Y.canonicalLogStructure 1) where
  hom :=
    { app U := CommMonCat.ofHom ((L.unitLift (f ⁻¹ᵁ U.unop)).comp
        ((Units.map (f.app U.unop).hom.toMonoidHom).comp (Y.trivialLogUnits U.unop)))
      naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ by
        symm
        refine L.eq_unitLift ?_
        have hn := ConcreteCategory.congr_hom (L.α.naturality ((Opens.map f.base).op.map i))
          (L.unitLift (f ⁻¹ᵁ U.unop) (Units.map (f.app U.unop).hom.toMonoidHom
            (Y.trivialLogUnits U.unop m)))
        refine hn.trans ?_
        change (X.presheaf.map _).hom ((L.α.app (op (f ⁻¹ᵁ U.unop))).hom (L.unitLift _ _)) = _
        rw [L.α_unitLift]
        exact (ConcreteCategory.congr_hom (f.naturality i) m.1).symm }
  comm U m := L.α_unitLift _ _

/-- Every log map into the trivial log structure is `toTrivialLogMap`. -/
lemma Hom.LogMap.eq_toTrivialLogMap {X Y : Scheme.{u}} {f : X ⟶ Y} {L : X.LogStructure}
    (φ : Hom.LogMap f L (Y.canonicalLogStructure 1)) : φ = Hom.toTrivialLogMap f L := by
  obtain ⟨hom, comm⟩ := φ
  have : hom = (Hom.toTrivialLogMap f L).hom :=
    NatTrans.ext <| funext fun U ↦ CommMonCat.hom_ext <| MonoidHom.ext fun m ↦
      L.eq_unitLift (comm U.unop m)
  subst this
  rfl

instance {X Y : Scheme.{u}} (f : X ⟶ Y) (L : X.LogStructure) :
    Subsingleton (Hom.LogMap f L (Y.canonicalLogStructure 1)) :=
  ⟨fun φ ψ ↦ φ.eq_toTrivialLogMap.trans ψ.eq_toTrivialLogMap.symm⟩

end Scheme

namespace LogScheme

/-- The identity morphism of a log scheme. -/
def Hom.id (X : LogScheme.{u}) : X.Hom X := ⟨𝟙 _, Scheme.idLogMap _⟩

/-- Right identity law for composition of log-scheme morphisms. -/
lemma Hom.comp_id {X Y : LogScheme.{u}} (f : X.Hom Y) : f.comp (Hom.id Y) = f := by
  cases f; rfl

/-- A log-smooth morphism is locally of finite presentation. -/
theorem Hom.IsLogSmooth.locallyOfFinitePresentation {X Y : LogScheme.{u}} {f : X.Hom Y}
    (h : f.IsLogSmooth) : LocallyOfFinitePresentation f.base :=
  h.1

/-- The identity of a log scheme is log-smooth. -/
theorem Hom.isLogSmooth_id (X : LogScheme.{u}) : (Hom.id X).IsLogSmooth := by
  refine ⟨inferInstanceAs (LocallyOfFinitePresentation (𝟙 X.toScheme)),
    fun T₀ T i a b _ _ _ _ _ hsq ↦ ⟨b, ?_, Hom.comp_id b⟩⟩
  rw [← hsq, Hom.comp_id]

/-- Morphisms into a log scheme with the trivial log structure are determined by their
underlying morphism of schemes. -/
lemma Hom.ext_of_trivial {X : LogScheme.{u}} {Y : Scheme.{u}}
    {f g : X.Hom ⟨Y, Y.canonicalLogStructure 1⟩} (h : f.base = g.base) : f = g := by
  obtain ⟨fb, fl⟩ := f
  obtain ⟨gb, gl⟩ := g
  subst h
  rw [Subsingleton.elim fl gl]

/-- Positive instance of the lifting clause: `𝔸¹_ℤ → Spec ℤ` with the trivial log structures
(`p = 1`) is log-smooth. -/
theorem Hom.isLogSmooth_affineLine :
    (⟨_, Scheme.Hom.canonicalLogMap
      (Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ))) 1⟩ :
      LogScheme.Hom ⟨Spec (.of (Polynomial ℤ)), (Spec (.of (Polynomial ℤ))).canonicalLogStructure 1⟩
        ⟨Spec (.of ℤ), (Spec (.of ℤ)).canonicalLogStructure 1⟩).IsLogSmooth := by
  refine ⟨?_, fun T₀ T i a b _ _ _ _ _ _ ↦ ?_⟩
  · change LocallyOfFinitePresentation (Spec.map _)
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)]
    exact (RingHom.finitePresentation_algebraMap (A := ℤ) (B := Polynomial ℤ)).mpr inferInstance
  obtain ⟨t, ht⟩ := (IsClosedImmersion.isAffine_surjective_of_isAffine i.base).2
    (a.base.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv Polynomial.X))
  let gb : T.toScheme ⟶ Spec (.of (Polynomial ℤ)) := T.toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Int.castRingHom _) t))
  refine ⟨⟨gb, Scheme.Hom.toTrivialLogMap gb _⟩, Hom.ext_of_trivial ?_, Hom.ext_of_trivial ?_⟩
  · change i.base ≫ gb = a.base
    refine ext_of_isAffine ?_
    rw [← cancel_epi (Scheme.ΓSpecIso (.of (Polynomial ℤ))).inv]
    ext1
    refine Polynomial.ringHom_ext (fun n ↦ ?_) ?_
    · exact (map_intCast _ n).trans (map_intCast _ n).symm
    · simp only [gb, Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply]
      rw [← ht]
      congr 1
      have h1 := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
        (Polynomial.eval₂RingHom (Int.castRingHom Γ(T.toScheme, ⊤)) t))) Polynomial.X
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at h1
      rw [← h1, Scheme.toSpecΓ_appTop]
      exact (Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(T.toScheme, ⊤)) _).trans
        (Polynomial.eval₂_X _ _)
  · exact specZIsTerminal.hom_ext _ _

end LogScheme

end AlgebraicGeometry

namespace ComplementaryLemmas
open AlgebraicGeometry
variable {X : Scheme.{u}}

/-- Sections of a fine log structure can be cancelled. -/
theorem LogStructure.IsFine.mul_left_cancel {L : X.LogStructure} (hL : LogStructure.IsFine L)
    {V : X.Opens} {m n n' : L.monoid.obj (op V)} (h : m * n = m * n') : n = n' := by
  have key : ∀ x : V, ∃ (W : X.Opens) (hW : W ≤ V), x.1 ∈ W ∧
      L.monoid.map (homOfLE hW).op n = L.monoid.map (homOfLE hW).op n' := by
    rintro ⟨x, hx⟩
    obtain ⟨U, hxU, Q, _, β, -, hβ⟩ := hL x
    have res {W₁ W₂ W₃ : X.Opens} (h₁ : W₂ ≤ W₁) (h₂ : W₃ ≤ W₂) (a : L.monoid.obj (op W₁)) :
        L.monoid.map (homOfLE h₂).op (L.monoid.map (homOfLE h₁).op a) =
          L.monoid.map (homOfLE (h₂.trans h₁)).op a := by
      rw [← ConcreteCategory.comp_apply, ← L.monoid.map_comp]
      rfl
    obtain ⟨W₁, hW₁, hx₁, q, a, ha⟩ := hβ.exists_associated (V := V ⊓ U) inf_le_right
      (L.monoid.map (homOfLE inf_le_left).op m) ⟨hx, hxU⟩
    obtain ⟨W₂, hW₂, hx₂, q₁, b, hb⟩ := hβ.exists_associated (V := W₁)
      (hW₁.trans inf_le_right) (L.monoid.map (homOfLE (hW₁.trans inf_le_left)).op n) hx₁
    obtain ⟨W₃, hW₃, hx₃, q₂, c, hc⟩ := hβ.exists_associated (V := W₂)
      (hW₂.trans (hW₁.trans inf_le_right))
      (L.monoid.map (homOfLE (hW₂.trans (hW₁.trans inf_le_left))).op n') hx₂
    have hU : W₃ ≤ U := hW₃.trans (hW₂.trans (hW₁.trans inf_le_right))
    have hV : W₃ ≤ V := hW₃.trans (hW₂.trans (hW₁.trans inf_le_left))
    replace ha := congrArg (L.monoid.map (homOfLE (hW₃.trans hW₂)).op) ha
    replace hb := congrArg (L.monoid.map (homOfLE hW₃).op) hb
    rw [map_mul, res, res, res] at ha hb
    rw [res] at hc
    replace h := congrArg (L.monoid.map (homOfLE hV).op) h
    rw [map_mul, map_mul] at h
    set a' := Units.map (L.monoid.map (homOfLE (hW₃.trans hW₂)).op).hom a
    set b' := Units.map (L.monoid.map (homOfLE hW₃).op).hom b
    let r := (L.monoid.map (homOfLE hU).op).hom.comp β
    have ha' : L.monoid.map (homOfLE hV).op m = r q * a' := ha.symm
    have hb' : L.monoid.map (homOfLE hV).op n = r q₁ * b' := hb.symm
    have hc' : L.monoid.map (homOfLE hV).op n' = r q₂ * c := hc.symm
    rw [ha', hb', hc'] at h
    have h₁ : r (q * q₁) * ↑(b' * c⁻¹) = r (q * q₂) := by
      rw [Units.val_mul, ← mul_assoc, Units.mul_inv_eq_iff_eq_mul, ← a'.isUnit.mul_left_inj]
      rw [map_mul, map_mul]
      calc r q * r q₁ * b' * a' = r q * a' * (r q₁ * b') := by ac_rfl
        _ = _ := by rw [h]; ac_rfl
    obtain ⟨W, hW, hxW, p, p', hp, hu, hpp⟩ := hβ.exists_mul_eq_mul hU (Units.isUnit _) h₁ hx₃
    refine ⟨W, hW.trans hV, hxW, ?_⟩
    rw [← res hV hW, ← res hV hW, hb', hc']
    rw [mul_assoc, mul_assoc] at hp
    replace hp := _root_.mul_left_cancel hp
    let r' := (L.monoid.map (homOfLE (hW.trans hU)).op).hom.comp β
    have hr (t : Q) : L.monoid.map (homOfLE hW).op (r t) = r' t := res hU hW (β t)
    set b'' := Units.map (L.monoid.map (homOfLE hW).op).hom b'
    set c'' := Units.map (L.monoid.map (homOfLE hW).op).hom c
    have hw : L.monoid.map (homOfLE hW).op ↑(b' * c⁻¹) = ↑(b'' * c''⁻¹) := by
      rw [← map_inv, ← map_mul]; rfl
    rw [hw] at hpp
    have hpp' : r' p = ↑(b'' * c''⁻¹) * r' p' := hpp
    have hu' : IsUnit (r' p') := hu
    have hb'' : L.monoid.map (homOfLE hW).op ↑b' = ↑b'' := rfl
    have hc'' : L.monoid.map (homOfLE hW).op ↑c = ↑c'' := rfl
    rw [map_mul, map_mul, hr, hr, hb'', hc'', ← hu'.mul_left_inj, ← c''⁻¹.isUnit.mul_left_inj]
    calc r' q₁ * b'' * r' p' * ↑c''⁻¹ = r' q₁ * (↑(b'' * c''⁻¹) * r' p') := by
          rw [Units.val_mul]; ac_rfl
      _ = r' q₂ * r' p' := by rw [← hpp', ← map_mul, hp, map_mul]
      _ = r' q₂ * (c'' * ↑c''⁻¹) * r' p' := by rw [Units.mul_inv, mul_one]
      _ = r' q₂ * c'' * r' p' * ↑c''⁻¹ := by ac_rfl
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨L.monoid, L.isSheaf⟩ (fun x : V ↦ (key x).choose) V
    (fun x ↦ homOfLE (key x).choose_spec.choose) (fun x hx ↦ ?_) _ _
    fun x ↦ (key x).choose_spec.choose_spec.2
  exact Opens.mem_iSup.2 ⟨⟨x, hx⟩, (key ⟨x, hx⟩).choose_spec.choose_spec.1⟩

/-- The log structure `M = 𝒪_X`, `α = id`. -/
def allSectionsLog (X : Scheme.{u}) : X.LogStructure where
  monoid := X.presheaf ⋙ forget₂ CommRingCat CommMonCat
  isSheaf := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr fun _ U sf hsf ↦ by
    let t : ∀ i, Γ(X, U i) := sf
    exact TopCat.Sheaf.existsUnique_gluing X.sheaf U t hsf
  α := 𝟙 _
  isLogStructure _ := Set.bijOn_id _

/-- The log structure `M = 𝒪_X` of a nonempty scheme is not fine: `0` cannot be cancelled. -/
theorem LogStructure.not_isFine_allSectionsLog (X : Scheme.{u}) [Nonempty X] :
    ¬ LogStructure.IsFine (allSectionsLog X) := fun h ↦
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.arbitrary X, trivial⟩⟩
  zero_ne_one (α := Γ(X, ⊤)) <| h.mul_left_cancel (V := ⊤) (m := (0 : Γ(X, ⊤)))
    ((zero_mul (0 : Γ(X, ⊤))).trans (zero_mul (1 : Γ(X, ⊤))).symm)

/-- The log structure of a chart by a finitely generated monoid with cancellation is fine. -/
theorem LogRing.isFine_spec_ofChart {R : Type u} [CommRing R] {N : Type} [CancelCommMonoid N]
    [Monoid.FG N] (β : N →* R) (hβ : ∀ n, IsUnit (β n) → n = 1)
    [Subsingleton (Spec (LogRing.ofChart β hβ).ring)] :
    LogStructure.IsFine (LogRing.ofChart β hβ).spec.logStructure := by
  let A := LogRing.ofChart β hβ
  intro x
  let e : A.spec.logStructure.monoid.obj (op ⊤) →* Rˣ × N :=
    (Pi.evalMonoidHom _ ⟨x, trivial⟩).comp ((MonoidHom.snd _ _).comp (A.sections ⊤).subtype)
  have he (m) : A.global (e m) = m := Subtype.ext (Prod.ext (m.2 _)
    (funext fun _ ↦ congrArg m.1.2 (Subtype.ext (Subsingleton.elim (α := Spec A.ring) _ _))))
  have top {V : (Spec A.ring).Opens} {y : Spec A.ring} (hy : y ∈ V) : V = ⊤ :=
    top_le_iff.mp fun z _ ↦ Subsingleton.elim (α := Spec A.ring) y z ▸ hy
  refine ⟨⊤, trivial, N, inferInstance, A.global.comp (MonoidHom.inr Rˣ N), inferInstance, ?_, ?_⟩
  · intro V hV m y hy
    obtain rfl := top hy
    refine ⟨⊤, le_rfl, hy, (e m).2, .map (A.spec.logStructure.monoid.map _).hom ?_⟩
    rw [← he m]
    exact .map A.global ⟨.map (MonoidHom.inl Rˣ N) (toUnits (e m).1),
      Prod.ext (one_mul _) (mul_one _)⟩
  · intro V hV q q' w hw h y hy
    obtain rfl := top hy
    have h' : (1, q) * e w = (1, q') := congrArg e h
    have h₁ : (e w).1 = 1 := (one_mul _).symm.trans (congrArg Prod.fst h')
    have h₂ : (e w).2 = 1 := hβ _ (((hw.map e).map (MonoidHom.snd Rˣ N)).map β)
    have hw' : w = 1 :=
      (he w).symm.trans ((congrArg A.global (Prod.ext h₁ h₂)).trans (map_one A.global))
    refine ⟨⊤, le_rfl, hy, 1, 1, ?_, ?_, ?_⟩
    · rw [mul_one, mul_one]
      exact (mul_one q).symm.trans ((congrArg (q * ·) h₂.symm).trans (congrArg Prod.snd h'))
    · rw [map_one, map_one]
      exact isUnit_one
    · rw [map_one, map_one, hw', map_one, mul_one]

/-- The morphism from `Spec k[ε]` with the chart `1 ↦ ε` to `Spec k` with the chart `⟨2, 3⟩ → 0` is
log smooth. -/
theorem Cusp.isLogSmooth_cuspToFat (k : Type u) [Field k] :
    (LogRing.specMap (Cusp.cuspToFat k)).IsLogSmooth :=
  ⟨Cusp.locallyOfFinitePresentation_cuspToFat k, fun _ _ i a b _ hT _ hs hker h ↦
    Cusp.exists_lift i a b hs hker hT.mul_left_cancel h⟩

/-- A log smooth morphism need not lift against a log scheme that is not fine. -/
theorem LogScheme.exists_isLogSmooth_not_exists_lift :
    ∃ (X Y : LogScheme.{u}) (f : X.Hom Y), f.IsLogSmooth ∧
      ∃ (T₀ T : LogScheme.{u}) (i : T₀.Hom T) (a : T₀.Hom X) (b : T.Hom Y),
        IsAffine T.toScheme ∧ IsClosedImmersion i.base ∧ i.logMap.IsStrict ∧
        RingHom.ker i.base.appTop.hom ^ 2 = ⊥ ∧ a.comp f = i.comp b ∧
        ¬ ∃ g : T.Hom X, i.comp g = a ∧ g.comp f = b :=
  ⟨_, _, _, Cusp.isLogSmooth_cuspToFat (ULift ℚ), Cusp.exists_square_without_lift _
    fun h ↦ two_ne_zero (congrArg ULift.down h)⟩

end ComplementaryLemmas

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] {K : Type u} [Field K] [Algebra R K] {X : Scheme.{u}}
  {f : X ⟶ Spec (.of K)}

/-- A `K`-scheme with good log-reduction is proper over `K`. -/
theorem HasGoodLogReduction.isProper {p : ℕ} (h : HasGoodLogReduction R p f) : IsProper f := by
  obtain ⟨𝒳, -⟩ := h
  have := 𝒳.isProper
  rw [show f = 𝒳.genericFiberIso.inv ≫ pullback.snd _ _ by
    rw [← 𝒳.genericFiberIso_hom_comp, Iso.inv_hom_id_assoc]]
  infer_instance

/-- Good log-reduction provides a model locally of finite presentation over `R`. -/
theorem HasGoodLogReduction.exists_locallyOfFinitePresentation {p : ℕ}
    (h : HasGoodLogReduction R p f) : ∃ 𝒳 : IntegralModel R f, LocallyOfFinitePresentation 𝒳.hom :=
  let ⟨𝒳, h𝒳⟩ := h; ⟨𝒳, h𝒳.1⟩

/-- Degenerate case: `Spec K` (any `K`-scheme isomorphic to it) has good log-reduction, with model
`Spec R` and the identity `(Spec R)_log → (Spec R)_log`. -/
theorem hasGoodLogReduction_of_isIso (p : ℕ) [IsIso f] : HasGoodLogReduction R p f :=
  ⟨{ model := Spec (.of R)
     hom := 𝟙 _
     isProper := inferInstance
     genericFiberIso := asIso (pullback.snd (𝟙 _) _) ≪≫ (asIso f).symm
     genericFiberIso_hom_comp := by simp }, LogScheme.Hom.isLogSmooth_id _⟩

/-- The log special fibre is unique up to isomorphism of log structures. -/
theorem IntegralModel.LogSpecialFibre.iso [IsLocalRing R] {p : ℕ} {𝒳 : IntegralModel R f}
    (S₁ S₂ : 𝒳.LogSpecialFibre p) :
    ∃ (χ : S₁.logStructure.Hom S₂.logStructure) (χ' : S₂.logStructure.Hom S₁.logStructure),
      χ.hom ≫ χ'.hom = 𝟙 _ ∧ χ'.hom ≫ χ.hom = 𝟙 _ :=
  S₁.isStrict.iso S₂.isStrict

/-- Degenerate case `p = 1`: the log special fibre of the trivial log structure is trivial, so
every section of its monoid sheaf is a unit. -/
theorem IntegralModel.logSpecialFibre_one_isUnit [IsLocalRing R] {𝒳 : IntegralModel R f}
    (S : 𝒳.LogSpecialFibre 1) (U) (m : S.logStructure.monoid.obj U) : IsUnit m := by
  obtain ⟨χ, -, -⟩ := S.isStrict _ (Scheme.Hom.canonicalLogMap (pullback.fst 𝒳.hom
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))) 1)
  apply S.logStructure.isUnit_of_isUnit_α m
  rw [← χ.comm]
  exact Scheme.canonicalLogStructure_one_isUnit _ U.unop _

/-- The canonical pre-log structure on `Spec ℤ` for `p = 2` (Fontaine §6.2.4 with `O_K = ℤ`):
sections invertible on `Spec ℤ[1/2]`, mapped into `𝒪` by inclusion. -/
noncomputable def specIntPreLog : (Spec (.of ℤ)).PreLogStructure :=
  ((Spec (.of ℤ)).canonicalLogStructure 2).toPreLogStructure

/-- The canonical log structure `(Spec ℤ)_log` for `p = 2` (Fontaine §6.2.4 with `O_K = ℤ`); it
is not the trivial one (`Scheme.canonicalLogStructure_two_not_trivial`). -/
noncomputable def specIntLog : (Spec (.of ℤ)).LogStructure :=
  (Spec (.of ℤ)).canonicalLogStructure 2

/-- The inclusion of the trivial log structure `𝒪^×` (the canonical one for `p = 1`) into
`(Spec ℤ)_log` (`p = 2`), a morphism of log structures on `Spec ℤ`. -/
noncomputable def trivialToSpecIntLog :
    ((Spec (.of ℤ)).canonicalLogStructure 1).Hom ((Spec (.of ℤ)).canonicalLogStructure 2) where
  hom :=
    { app _ := CommMonCat.ofHom (Submonoid.inclusion fun a ha x hx ↦
        ha ⟨hx.1, by rw [Nat.cast_one, Scheme.basicOpen_one]; trivial⟩)
      naturality _ _ _ := rfl }
  comm := rfl

/-- The log map `(𝔸¹_ℤ)_log → (Spec ℤ)_log` (`p = 2`) over the structure morphism
`𝔸¹_ℤ → Spec ℤ`, given by pulling back sections along `ℤ → ℤ[X]`. -/
noncomputable def affineLineLogMap :
    Scheme.Hom.LogMap (Spec.map (CommRingCat.ofHom (Polynomial.C : ℤ →+* Polynomial ℤ)))
      ((Spec (.of (Polynomial ℤ))).canonicalLogStructure 2)
      ((Spec (.of ℤ)).canonicalLogStructure 2) :=
  Scheme.Hom.canonicalLogMap _ 2

/-- The log scheme `(Spec ℤ)_log` (`p = 2`). -/
noncomputable def specIntLogScheme : LogScheme.{0} :=
  ⟨Spec (.of ℤ), (Spec (.of ℤ)).canonicalLogStructure 2⟩

/-- The log scheme `(𝔸¹_ℤ)_log` (`p = 2`). -/
noncomputable def affineLineLogScheme : LogScheme.{0} :=
  ⟨Spec (.of (Polynomial ℤ)), (Spec (.of (Polynomial ℤ))).canonicalLogStructure 2⟩

/-- The morphism of log schemes `(𝔸¹_ℤ)_log → (Spec ℤ)_log` (`p = 2`). -/
noncomputable def affineLineLogHom : affineLineLogScheme.Hom specIntLogScheme :=
  ⟨_, affineLineLogMap⟩

end AlgebraicGeometry

namespace AlgebraicGeometry

namespace LogSpecialFibrePrep

section LogPointPlumbing

variable (Y : Scheme.{u})

/-- Sections over an empty open form a trivial ring. -/
lemma subsingleton_Γ_of_isEmpty {U : Y.Opens} (h : IsEmpty U) : Subsingleton Γ(Y, U) := by
  have hU : U = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h.false ⟨x, hx⟩).elim
  subst hU
  infer_instance

/-- Restriction of `ℕ`-valued functions along `V ≤ U`. -/
def restrictNat {U V : Y.Opens} (h : V ≤ U) :
    Multiplicative (U → ℕ) →* Multiplicative (V → ℕ) where
  toFun n := Multiplicative.ofAdd fun x ↦ n.toAdd ⟨x.1, h x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- `n ↦ 0^n` (`1` if `n = 0`, else `0`). -/
noncomputable def zeroPow (U : Y.Opens) : Multiplicative (U → ℕ) →* Γ(Y, U) where
  toFun n := if n = 1 then 1 else 0
  map_one' := if_pos rfl
  map_mul' a b := by
    by_cases ha : a = 1
    · subst ha; simp
    by_cases hb : b = 1
    · subst hb; simp
    have hab : a * b ≠ 1 := fun h ↦ ha <| Multiplicative.toAdd.injective <| funext fun x ↦ by
      have := congrFun (congrArg Multiplicative.toAdd h) x
      simp only [toAdd_mul, Pi.add_apply, toAdd_one, Pi.zero_apply] at this ⊢
      omega
    simp [ha, hb, hab]

variable [Subsingleton Y]

/-- On a one-point scheme, restriction to a nonempty open detects `n = 0`. -/
lemma restrictNat_eq_one_iff {U V : Y.Opens} (h : V ≤ U) [Nonempty V] (n) :
    restrictNat Y h n = 1 ↔ n = 1 := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ hn ▸ map_one _⟩
  obtain ⟨x₀⟩ := ‹Nonempty V›
  apply Multiplicative.toAdd.injective
  funext y
  obtain rfl : y = ⟨x₀.1, h x₀.2⟩ := Subtype.ext (Subsingleton.elim _ _)
  exact congrFun (congrArg Multiplicative.toAdd hn) x₀

/-- The monoid sheaf of the standard log point: `V ↦ 𝒪(V)^× × (V → ℕ)`. -/
noncomputable def logPointMonoid : TopCat.Presheaf CommMonCat.{u} Y.carrier where
  obj U := CommMonCat.of ((Γ(Y, U.unop))ˣ × Multiplicative (U.unop → ℕ))
  map i := CommMonCat.ofHom <| MonoidHom.prodMap
    (Units.map (Y.presheaf.map i).hom.toMonoidHom) (restrictNat Y (leOfHom i.unop))
  map_id U := CommMonCat.hom_ext (MonoidHom.ext fun a ↦ Prod.ext
    (Units.ext (ConcreteCategory.congr_hom (Y.presheaf.map_id U) a.1.1)) rfl)
  map_comp i j := CommMonCat.hom_ext (MonoidHom.ext fun a ↦ Prod.ext
    (Units.ext (ConcreteCategory.congr_hom (Y.presheaf.map_comp i j) a.1.1)) rfl)

omit [Subsingleton Y] in
/-- Sections of `logPointMonoid` over an empty open form a trivial monoid. -/
lemma subsingleton_logPointMonoid {V : Y.Opens} (h : IsEmpty V) :
    Subsingleton ((logPointMonoid Y).obj (op V)) := by
  have := subsingleton_Γ_of_isEmpty Y h
  refine ⟨fun a b ↦ Prod.ext (Units.ext (Subsingleton.elim _ _)) ?_⟩
  exact Multiplicative.toAdd.injective (funext fun x ↦ (h.false x).elim)

/-- `logPointMonoid` is a sheaf (the topology of a one-point space is indiscrete). -/
lemma logPointMonoid_isSheaf : (logPointMonoid Y).IsSheaf :=
  TopCat.Presheaf.isSheaf_of_isTerminal_of_indiscrete (IndiscreteTopology.eq_top _) _ <|
    have := subsingleton_logPointMonoid Y (V := ⊥) ⟨fun x ↦ by simpa using x.2⟩
    IsTerminal.ofUniqueHom (fun _ ↦ CommMonCat.ofHom 1)
      fun _ _ ↦ CommMonCat.hom_ext (MonoidHom.ext fun _ ↦ Subsingleton.elim _ _)

end LogPointPlumbing

section LogPoint

variable (Y : Scheme.{u})

/-- Sections of a log structure over an empty open form a trivial monoid. -/
lemma subsingleton_logStructure_of_isEmpty (L : Y.LogStructure) {V : Y.Opens} (h : IsEmpty V) :
    Subsingleton (L.monoid.obj (op V)) := by
  have hV : V = ⊥ := eq_bot_iff.mpr fun x hx ↦ (h.false ⟨x, hx⟩).elim
  have it := TopCat.Sheaf.isTerminalOfEqEmpty ⟨L.monoid, L.isSheaf⟩ hV
  have h1 := it.hom_ext (𝟙 _) (CommMonCat.ofHom 1)
  refine ⟨fun a b ↦ ?_⟩
  rw [show a = 1 from ConcreteCategory.congr_hom h1 a,
    show b = 1 from ConcreteCategory.congr_hom h1 b]

variable [Subsingleton Y]

/-- The structure map of the standard log point: `(u, n) ↦ u · 0^n`. -/
noncomputable def logPointα : logPointMonoid Y ⟶ Y.presheaf ⋙ forget₂ CommRingCat CommMonCat where
  app U := CommMonCat.ofHom ((Units.coeHom _).comp (MonoidHom.fst _ _) *
    (zeroPow Y U.unop).comp (MonoidHom.snd _ _))
  naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
    change (Y.presheaf.map i).hom a.1 * zeroPow Y _ (restrictNat Y (leOfHom i.unop) a.2) =
      (Y.presheaf.map i).hom (a.1 * zeroPow Y _ a.2)
    rw [map_mul]
    congr 1
    by_cases hV : Nonempty V.unop
    · simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, restrictNat_eq_one_iff]
      split_ifs with h1 h2 h2
      · simp
      · exact absurd ((restrictNat_eq_one_iff Y _ _).mp h1) h2
      · exact absurd (by rw [h2]; exact map_one _) h1
      · simp
    · have := subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)
      exact Subsingleton.elim _ _

/-- The standard log point on a one-point scheme `Y`: `M = 𝒪^× × ℕ`, `(u, n) ↦ u · 0^n`. -/
noncomputable def logPoint : Y.LogStructure where
  monoid := logPointMonoid Y
  isSheaf := logPointMonoid_isSheaf Y
  α := logPointα Y
  isLogStructure U := by
    refine ⟨fun _ h ↦ h, ?_, fun a ha ↦ ⟨(ha.unit, 1), ?_, ?_⟩⟩
    · intro a ha b hb hab
      by_cases hU : Nonempty U.unop
      · have key : ∀ c : (logPointMonoid Y).obj U,
            IsUnit (((logPointα Y).app U).hom c) → c.2 = 1 := fun c hc ↦ by
          have hz : IsUnit (zeroPow Y _ c.2) := isUnit_of_mul_isUnit_right hc
          by_contra hne
          simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hne] at hz
          exact not_isUnit_zero hz
        have ha2 := key a ha
        have hb2 := key b hb
        change (a.1 : Γ(Y, U.unop)) * zeroPow Y _ a.2 = b.1 * zeroPow Y _ b.2 at hab
        rw [ha2, hb2, map_one, mul_one, mul_one] at hab
        exact Prod.ext (Units.ext hab) (ha2.trans hb2.symm)
      · exact (subsingleton_logPointMonoid Y (not_nonempty_iff.mp hU)).elim _ _
    · show IsUnit (_ * zeroPow Y _ 1)
      simpa using ha
    · show _ * zeroPow Y _ 1 = a
      simp

end LogPoint

section LogPointApplyPlumbing

variable (Y : Scheme.{u}) [Subsingleton Y]

/-- The value of the structure map of the standard log point. -/
lemma logPointα_apply (V : Y.Opens) (a : (logPointMonoid Y).obj (op V)) :
    ((logPointα Y).app (op V)).hom a = (a.1 : Γ(Y, V)) * zeroPow Y V a.2 := rfl

end LogPointApplyPlumbing

section PadicPlumbing

variable (p : ℕ) [Fact p.Prime]

/-- `x = w p^n` with `w` a unit determines the unit coefficient and the valuation. -/
lemma unitCoeff_eq_of_eq {x : ℤ_[p]} (hx : x ≠ 0) {w : ℤ_[p]ˣ} {n : ℕ}
    (h : x = w * (p : ℤ_[p]) ^ n) : PadicInt.unitCoeff hx = w ∧ x.valuation = n := by
  have hw : (w : ℤ_[p]).valuation = 0 := by
    have h' := PadicInt.valuation_mul (Units.ne_zero w) (Units.ne_zero w⁻¹)
    rw [Units.mul_inv, PadicInt.valuation_one] at h'
    omega
  have hv : x.valuation = n := by
    rw [h, PadicInt.valuation_mul (Units.ne_zero w) (pow_ne_zero _ (NeZero.ne _)),
      PadicInt.valuation_pow, PadicInt.valuation_p, hw, mul_one, zero_add]
  refine ⟨Units.ext ?_, hv⟩
  have hs := PadicInt.unitCoeff_spec hx
  rw [hv] at hs
  exact mul_right_cancel₀ (pow_ne_zero _ (NeZero.ne _)) (hs.symm.trans h)

/-- `x = u p^n ↦ (u, n)` on the nonzero elements of `ℤ_p`. -/
noncomputable def decomp : nonZeroDivisors ℤ_[p] →* ℤ_[p]ˣ × Multiplicative ℕ where
  toFun x :=
    (PadicInt.unitCoeff (mem_nonZeroDivisors_iff_ne_zero.mp x.2), .ofAdd (x : ℤ_[p]).valuation)
  map_one' := by
    obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (x := 1) one_ne_zero (w := 1) (n := 0) (by simp)
    exact Prod.ext h1 (congrArg Multiplicative.ofAdd h2)
  map_mul' x y := by
    have hx := mem_nonZeroDivisors_iff_ne_zero.mp x.2
    have hy := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (x := (x * y : nonZeroDivisors ℤ_[p]))
      (mem_nonZeroDivisors_iff_ne_zero.mp (x * y).2)
      (w := PadicInt.unitCoeff hx * PadicInt.unitCoeff hy)
      (n := (x : ℤ_[p]).valuation + (y : ℤ_[p]).valuation) (by
        rw [Submonoid.coe_mul]
        conv_lhs => rw [PadicInt.unitCoeff_spec hx, PadicInt.unitCoeff_spec hy]
        push_cast; ring)
    exact Prod.ext h1 (congrArg Multiplicative.ofAdd h2)

/-- `x = u p^n` for `(u, n) = decomp x`. -/
lemma decomp_spec (x : nonZeroDivisors ℤ_[p]) :
    (x : ℤ_[p]) = ((decomp p x).1 : ℤ_[p]) * (p : ℤ_[p]) ^ (decomp p x).2.toAdd :=
  PadicInt.unitCoeff_spec (mem_nonZeroDivisors_iff_ne_zero.mp x.2)

/-- `Spec ℤ_p`. -/
noncomputable abbrev SZp : Scheme.{0} := Spec (.of ℤ_[p])

/-- The closed point of `Spec ℤ_p`. -/
noncomputable abbrev sZp : SZp p := IsLocalRing.closedPoint (CommRingCat.of ℤ_[p])

/-- A section near the closed point, read in `ℤ_p = 𝒪_{Spec ℤ_p, s}`. -/
noncomputable def germZp (U : (SZp p).Opens) (hU : sZp p ∈ U) : Γ(SZp p, U) →+* ℤ_[p] :=
  ((SZp p).presheaf.germ U _ hU ≫ (stalkClosedPointIso (.of ℤ_[p])).hom).hom

/-- A section over an open containing the closed point is determined by its germ. -/
lemma germZp_injective (U : (SZp p).Opens) (hU : sZp p ∈ U) :
    Function.Injective (germZp p U hU) := by
  intro a b hab
  have hg : (SZp p).presheaf.germ U _ hU a = (SZp p).presheaf.germ U _ hU b :=
    (stalkClosedPointIso (.of ℤ_[p])).commRingCatIsoToRingEquiv.injective hab
  refine TopCat.Presheaf.section_ext (SZp p).sheaf U a b fun y hy ↦ ?_
  have hsp := IsLocalRing.specializes_closedPoint (R := ℤ_[p]) y
  have h1 := (SZp p).presheaf.germ_stalkSpecializes_apply hU hsp a
  have h2 := (SZp p).presheaf.germ_stalkSpecializes_apply hU hsp b
  exact h1.symm.trans ((congrArg _ hg).trans h2)

/-- The germ of the restriction of a global section `r` is `r`. -/
lemma germZp_res_top (U : (SZp p).Opens) (hU : sZp p ∈ U) (r : ℤ_[p]) :
    germZp p U hU ((SZp p).presheaf.map (homOfLE le_top).op
      ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)) = r := by
  have := ConcreteCategory.congr_hom (germ_stalkClosedPointIso_hom (.of ℤ_[p]))
    ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)
  simp only [germZp, CommRingCat.hom_comp, RingHom.comp_apply,
    TopCat.Presheaf.germ_res_apply] at this ⊢
  exact this.trans (by simp)

end PadicPlumbing

section StrictPlumbing

/-- Constant functions. -/
def constNat {Y : Scheme.{u}} (V : Y.Opens) : Multiplicative ℕ →* Multiplicative (V → ℕ) where
  toFun n := .ofAdd fun _ ↦ n.toAdd
  map_one' := rfl
  map_mul' _ _ := rfl

open scoped Classical in
/-- The value of `n : V → ℕ` at the point (`0` if `V = ∅`). -/
noncomputable def evalNat {Y : Scheme.{u}} (V : Y.Opens) :
    Multiplicative (V → ℕ) →* Multiplicative ℕ where
  toFun n := if h : Nonempty V then .ofAdd (n.toAdd h.some) else 1
  map_one' := by split_ifs <;> rfl
  map_mul' a b := by split_ifs <;> rfl

/-- `0^n` of a constant function is `0^n`. -/
lemma zeroPow_constNat {Y : Scheme.{u}} (V : Y.Opens) (x : Multiplicative ℕ) :
    zeroPow Y V (constNat V x) = 0 ^ x.toAdd := by
  by_cases hV : Nonempty V
  · obtain ⟨v⟩ := hV
    by_cases hx : x.toAdd = 0
    · have : constNat V x = 1 := Multiplicative.toAdd.injective (funext fun _ ↦ hx)
      rw [this, map_one, hx, pow_zero]
    · have : constNat V x ≠ 1 := fun h ↦ hx (congrFun (congrArg Multiplicative.toAdd h) v)
      simp only [zeroPow, MonoidHom.coe_mk, OneHom.coe_mk, if_neg this, zero_pow hx]
  · have := subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)
    exact Subsingleton.elim _ _

/-- On a one-point scheme every `n : V → ℕ` is constant. -/
lemma eq_constNat_evalNat {Y : Scheme.{u}} [Subsingleton Y] (V : Y.Opens) [h : Nonempty V]
    (n : Multiplicative (V → ℕ)) : n = constNat V (evalNat V n) := by
  apply Multiplicative.toAdd.injective
  funext x
  simp only [constNat, evalNat, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos h, toAdd_ofAdd]
  exact congrArg (Multiplicative.toAdd n) (Subtype.ext (Subsingleton.elim (α := Y) _ _))

/-- Evaluating a constant function. -/
lemma evalNat_constNat {Y : Scheme.{u}} (V : Y.Opens) [h : Nonempty V] (x : Multiplicative ℕ) :
    evalNat V (constNat V x) = x := by
  simp [constNat, evalNat, dif_pos h]

/-- Evaluation commutes with restriction on a one-point scheme. -/
lemma evalNat_restrictNat {Y : Scheme.{u}} [Subsingleton Y] {U V : Y.Opens} (hle : V ≤ U)
    [h : Nonempty V] (n : Multiplicative (U → ℕ)) :
    evalNat V (restrictNat Y hle n) = evalNat U n := by
  have hU : Nonempty U := ⟨⟨h.some.1, hle h.some.2⟩⟩
  simp only [evalNat, restrictNat, MonoidHom.coe_mk, OneHom.coe_mk, dif_pos h, dif_pos hU,
    toAdd_ofAdd]
  exact congrArg (fun k ↦ Multiplicative.ofAdd (Multiplicative.toAdd n k))
    (Subtype.ext (Subsingleton.elim (α := Y) _ _))

variable (p : ℕ) [Fact p.Prime] {Y : Scheme.{0}} [Subsingleton Y] (g : Y ⟶ SZp p)

omit [Subsingleton Y] in
/-- Every open lies in the preimage of `⊤`. -/
lemma le_preimage_top (V : Y.Opens) : V ≤ g ⁻¹ᵁ ⊤ := fun _ _ ↦ trivial

/-- `ℤ_p → 𝒪_Y(V)` through `g`. -/
noncomputable def toFibre (V : Y.Opens) : ℤ_[p] →+* Γ(Y, V) :=
  (Y.presheaf.map (homOfLE (le_preimage_top p g V)).op).hom.comp
    ((g.app ⊤).hom.comp (Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom)

omit [Subsingleton Y] in
/-- `toFibre` commutes with restriction. -/
lemma toFibre_res {V W : Y.Opens} (i : W ⟶ V) (r : ℤ_[p]) :
    (Y.presheaf.map i.op).hom (toFibre p g V r) = toFibre p g W r := by
  simp only [toFibre, RingHom.comp_apply]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

omit [Subsingleton Y] in
/-- `g♯` of the restriction of a global section `r` is `toFibre r`. -/
lemma app_res_top (U : (SZp p).Opens) (r : ℤ_[p]) :
    (g.app U).hom ((SZp p).presheaf.map (homOfLE le_top : U ⟶ ⊤).op
      ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)) = toFibre p g (g ⁻¹ᵁ U) r := by
  have := ConcreteCategory.congr_hom (g.naturality (homOfLE le_top : U ⟶ ⊤).op)
    ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom r)
  simp only [CommRingCat.comp_apply] at this
  rw [this]
  rfl

omit [Subsingleton Y] in
variable {p g} in
/-- If `g` lands in the closed point, the preimage of an open missing it is empty. -/
lemma isEmpty_preimage (hg : ∀ y, g.base y = sZp p) {U : (SZp p).Opens} (hU : sZp p ∉ U) :
    IsEmpty (g ⁻¹ᵁ U) :=
  ⟨fun y ↦ hU (hg y.1 ▸ y.2)⟩

end StrictPlumbing

section ModelPlumbing

variable (p : ℕ) [Fact p.Prime]

/-- `Spec ℤ_p` as the (smooth, proper) integral model of the `ℚ_p`-point `Spec ℚ_p`. -/
noncomputable def integralModel : IntegralModel ℤ_[p] (𝟙 (Spec (.of ℚ_[p]))) where
  model := Spec (.of ℤ_[p])
  hom := 𝟙 _
  isProper := inferInstance
  genericFiberIso := asIso (pullback.snd (𝟙 _) _)
  genericFiberIso_hom_comp := by simp

/-- The special fibre `Spec ℤ_p ×_{ℤ_p} 𝔽_p` of the model. -/
noncomputable abbrev specialFibre : Scheme.{0} :=
  pullback (integralModel p).hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))

/-- The projection `X_k → 𝒳` of the special fibre. -/
noncomputable abbrev fibreFst : specialFibre p ⟶ SZp p :=
  pullback.fst (integralModel p).hom (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))

/-- The special fibre maps to the closed point. -/
lemma fst_specialFibre (y : specialFibre p) : fibreFst p y = sZp p := by
  have h := congrArg (fun φ ↦ φ y) (pullback.condition (f := (integralModel p).hom)
    (g := Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p]))))
  simp only [Scheme.Hom.comp_apply] at h
  change fibreFst p y = _ at h
  rw [h]
  exact IsLocalRing.PrimeSpectrum.comap_residue ℤ_[p] _

/-- `p = 0` on the special fibre. -/
lemma natCast_specialFibre (V : (specialFibre p).Opens) :
    ((p : ℕ) : Γ(specialFibre p, V)) = 0 := by
  have hk : ((p : ℕ) : IsLocalRing.ResidueField ℤ_[p]) = 0 := by
    rw [← map_natCast (IsLocalRing.residue ℤ_[p]), IsLocalRing.residue_eq_zero_iff,
      PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.mem_span_singleton_self _
  have h0 : ((p : ℕ) : Γ(Spec (.of (IsLocalRing.ResidueField ℤ_[p])), ⊤)) = 0 := by
    apply (Scheme.ΓSpecIso (.of (IsLocalRing.ResidueField ℤ_[p])))
      |>.commRingCatIsoToRingEquiv.injective
    rw [map_natCast, map_zero]
    exact hk
  rw [← map_natCast ((specialFibre p).presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom p,
    ← map_natCast (pullback.snd (integralModel p).hom
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p])))).appTop.hom p, h0, map_zero,
    map_zero]

end ModelPlumbing

section LogPointBasics

variable {Y : Scheme.{u}}

/-- For a log structure, the inverse of `α` on units, as a monoid hom `𝒪(V)^× → M(V)`. -/
noncomputable def unitLift (L : Y.LogStructure) (V : Y.Opens) : Γ(Y, V)ˣ →* L.monoid.obj (op V) :=
  have H := fun u : Γ(Y, V)ˣ ↦ (L.isLogStructure (op V)).surjOn
    (u.isUnit : IsUnit (u : Γ(Y, V)))
  { toFun u := (H u).choose
    map_one' := by
      have h1 := (H 1).choose_spec
      refine (L.isLogStructure (op V)).injOn h1.1 (show IsUnit _ by rw [map_one]; exact isUnit_one)
        ?_
      rw [h1.2, map_one, Units.val_one]
    map_mul' a b := by
      have ha := (H a).choose_spec
      have hb := (H b).choose_spec
      have hab := (H (a * b)).choose_spec
      refine (L.isLogStructure (op V)).injOn hab.1
        (show IsUnit _ by rw [map_mul, ha.2, hb.2]; exact (a * b).isUnit) ?_
      rw [hab.2, map_mul, ha.2, hb.2, Units.val_mul] }

/-- `α ∘ unitLift` is the inclusion of units. -/
lemma α_unitLift (L : Y.LogStructure) (V : Y.Opens) (u : Γ(Y, V)ˣ) :
    (L.α.app (op V)).hom (unitLift L V u) = (u : Γ(Y, V)) :=
  ((L.isLogStructure (op V)).surjOn (u.isUnit : IsUnit (u : Γ(Y, V)))).choose_spec.2

/-- A section whose image under `α` is the unit `u` is `unitLift u`. -/
lemma eq_unitLift (L : Y.LogStructure) {V : Y.Opens} {u : Γ(Y, V)ˣ} {m : L.monoid.obj (op V)}
    (hm : (L.α.app (op V)).hom m = (u : Γ(Y, V))) : m = unitLift L V u :=
  (L.isLogStructure (op V)).injOn (show IsUnit _ by rw [hm]; exact u.isUnit)
    (show IsUnit _ by rw [α_unitLift]; exact u.isUnit) (hm.trans (α_unitLift L V u).symm)

/-- Naturality of `α`, applied to a section. -/
lemma α_map_apply (L : Y.LogStructure) {U V : Y.Opens} (i : op U ⟶ op V)
    (m : L.monoid.obj (op U)) :
    (L.α.app (op V)).hom (L.monoid.map i m) = (Y.presheaf.map i).hom ((L.α.app (op U)).hom m) :=
  ConcreteCategory.congr_hom (L.α.naturality i) m

end LogPointBasics

section Padic

variable (p : ℕ) [Fact p.Prime]

/-- A section of `(Spec ℤ_p)_log` near the closed point has nonzero germ. -/
lemma germZp_ne_zero (U : (SZp p).Opens) (hU : sZp p ∈ U)
    (m : (SZp p).canonicalLogSubmonoid p U) : germZp p U hU m.1 ≠ 0 := by
  intro h0
  have hm0 : m.1 = 0 := germZp_injective p U hU (h0.trans (map_zero _).symm)
  have hU' : U = ⊤ := IsLocalRing.closed_point_mem_iff.mp hU
  have hle : (SZp p).basicOpen ((p : ℕ) : Γ(SZp p, ⊤)) ≤ ⊥ := fun x hx ↦ by
    have := m.2 ⟨by rw [hU']; trivial, hx⟩
    rwa [hm0, Scheme.basicOpen_zero] at this
  rw [le_bot_iff, basicOpen_eq_bot_iff] at hle
  have := congrArg (Scheme.ΓSpecIso (.of ℤ_[p])).hom.hom hle
  rw [map_natCast, map_zero] at this
  exact NeZero.ne (p : ℤ_[p]) this

/-- `M_{Spec ℤ_p}(U) → ℤ_p ∖ 0` near the closed point. -/
noncomputable def toNZD (U : (SZp p).Opens) (hU : sZp p ∈ U) :
    (SZp p).canonicalLogSubmonoid p U →* nonZeroDivisors ℤ_[p] :=
  ((germZp p U hU).toMonoidHom.comp (Submonoid.subtype _)).codRestrict _
    fun m ↦ mem_nonZeroDivisors_of_ne_zero (germZp_ne_zero p U hU m)

end Padic

section Strict

variable (p : ℕ) [Fact p.Prime] {Y : Scheme.{0}} [Subsingleton Y] (g : Y ⟶ SZp p)

open scoped Classical in
omit [Subsingleton Y] in
/-- `M_{Spec ℤ_p}(U) → M(g⁻¹U)`, `u p^n ↦ (ū, n)`. -/
noncomputable def specialMap (U : (SZp p).Opens) :
    (SZp p).canonicalLogSubmonoid p U →* (logPointMonoid Y).obj (op (g ⁻¹ᵁ U)) :=
  if hU : sZp p ∈ U then
    (MonoidHom.prodMap (Units.map (toFibre p g (g ⁻¹ᵁ U)).toMonoidHom)
      (constNat (g ⁻¹ᵁ U))).comp ((decomp p).comp (toNZD p U hU))
  else 1

omit [Subsingleton Y] in
open scoped Classical in
/-- `specialMap` near the closed point. -/
lemma specialMap_of_mem (U : (SZp p).Opens) (hU : sZp p ∈ U) (m) :
    specialMap p g U m = (Units.map (toFibre p g _).toMonoidHom (decomp p (toNZD p U hU m)).1,
      constNat _ (decomp p (toNZD p U hU m)).2) := by
  unfold specialMap
  exact DFunLike.congr_fun (dif_pos hU) m

/-- A section of `(Spec ℤ_p)_log` near the closed point is `u p^n`. -/
lemma canonical_decomp (U : (SZp p).Opens) (hU : sZp p ∈ U)
    (m : (SZp p).canonicalLogSubmonoid p U) :
    m.1 = (SZp p).presheaf.map (homOfLE le_top : U ⟶ ⊤).op ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom
      ((decomp p (toNZD p U hU m)).1 : ℤ_[p])) *
      ((p : ℕ) : Γ(SZp p, U)) ^ (decomp p (toNZD p U hU m)).2.toAdd := by
  apply germZp_injective p U hU
  rw [map_mul, map_pow, map_natCast, germZp_res_top]
  exact decomp_spec p (toNZD p U hU m)

variable (hg : ∀ y, g.base y = sZp p) (hp : ∀ V : Y.Opens, ((p : ℕ) : Γ(Y, V)) = 0)

/-- The log map `M_{Spec ℤ_p} → g_* M` of the log special fibre, `u p^n ↦ (ū, n)`. -/
noncomputable def specialLogMap :
    Scheme.Hom.LogMap g (logPoint Y) ((SZp p).canonicalLogStructure p) where
  hom :=
    { app U := CommMonCat.ofHom (specialMap p g U.unop)
      naturality U V i := CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ by
        by_cases hV : sZp p ∈ V.unop
        · have hU : sZp p ∈ U.unop := leOfHom i.unop hV
          have hn : toNZD p V.unop hV (((SZp p).canonicalLogMonoid p).map i m) =
              toNZD p U.unop hU m :=
            Subtype.ext (by
              change (stalkClosedPointIso (.of ℤ_[p])).hom.hom ((SZp p).presheaf.germ _ _ hV
                  ((SZp p).presheaf.map i m.1)) =
                (stalkClosedPointIso (.of ℤ_[p])).hom.hom ((SZp p).presheaf.germ _ _ hU m.1)
              rw [TopCat.Presheaf.germ_res_apply'])
          change specialMap p g V.unop (((SZp p).canonicalLogMonoid p).map i m) =
            (logPointMonoid Y).map _ (specialMap p g U.unop m)
          erw [specialMap_of_mem p g _ hV, specialMap_of_mem p g _ hU, hn]
          exact Prod.ext (Units.ext (toFibre_res p g _ _).symm) rfl
        · exact (subsingleton_logPointMonoid Y (isEmpty_preimage hg hV)).elim _ _ }
  comm U m := by
    by_cases hU : sZp p ∈ U
    · change ((logPointα Y).app (op (g ⁻¹ᵁ U))).hom (specialMap p g U m) = (g.app U).hom m.1
      erw [logPointα_apply, specialMap_of_mem p g U hU]
      rw [canonical_decomp p U hU m, map_mul,
        map_pow, map_natCast, app_res_top, hp, zeroPow_constNat]
      rfl
    · exact @Subsingleton.elim _ (subsingleton_Γ_of_isEmpty Y (isEmpty_preimage hg hU)) _ _

/-- `p ∈ M_{Spec ℤ_p}(Spec ℤ_p)`. -/
noncomputable def pSection : (SZp p).canonicalLogSubmonoid p ⊤ :=
  ⟨((p : ℕ) : Γ(SZp p, ⊤)), by change (⊤ : (SZp p).Opens) ⊓ _ ≤ _; exact inf_le_right⟩

omit [Subsingleton Y] in
/-- `p ↦ (1, 1)`. -/
lemma specialMap_pSection :
    specialMap p g ⊤ (pSection p) = (1, constNat (g ⁻¹ᵁ ⊤) (.ofAdd 1)) := by
  rw [specialMap_of_mem p g ⊤ trivial]
  have hx : ((toNZD p ⊤ trivial (pSection p) : nonZeroDivisors ℤ_[p]) : ℤ_[p]) = p :=
    by change germZp p ⊤ trivial ((p : ℕ) : Γ(SZp p, ⊤)) = p; exact map_natCast _ p
  obtain ⟨h1, h2⟩ := unitCoeff_eq_of_eq p (mem_nonZeroDivisors_iff_ne_zero.mp
    (toNZD p ⊤ trivial (pSection p)).2) (w := 1) (n := 1) (by rw [hx]; simp)
  have hd : decomp p (toNZD p ⊤ trivial (pSection p)) = (1, .ofAdd 1) :=
    Prod.ext h1 (congrArg Multiplicative.ofAdd h2)
  rw [hd, map_one]

variable {p g}

/-- `π = ψ(p)` restricted to `V`. -/
noncomputable def piElt (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) :
    L.monoid.obj (op V) :=
  L.monoid.map (homOfLE (le_preimage_top p g V)).op ((ψ.hom.app (op ⊤)).hom (pSection p))

omit [Subsingleton Y] in
/-- `π` is compatible with restriction. -/
lemma piElt_res (L : Y.LogStructure) (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p))
    {V W : (Y.Opens)ᵒᵖ} (i : V ⟶ W) : L.monoid.map i (piElt L ψ V.unop) = piElt L ψ W.unop := by
  rw [piElt, piElt, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

include hp in
omit [Subsingleton Y] in
/-- `α(π) = 0`. -/
lemma α_piElt (L : Y.LogStructure) (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p))
    (V : Y.Opens) : (L.α.app (op V)).hom (piElt L ψ V) = (0 : Γ(Y, V)) := by
  rw [piElt, α_map_apply, ψ.comm ⊤ (pSection p)]
  have h1 : (((SZp p).canonicalLogStructure p).α.app (op ⊤)).hom (pSection p) =
      ((p : ℕ) : Γ(SZp p, ⊤)) := rfl
  rw [h1, map_natCast, map_natCast, hp]

/-- The map `M → L`, `(u, n) ↦ α_L⁻¹(u) · π^n`. -/
noncomputable def chiMap (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) :
    (logPointMonoid Y).obj (op V) →* L.monoid.obj (op V) :=
  (unitLift L V).comp (MonoidHom.fst _ _) *
    ((powersHom _ (piElt L ψ V)).comp (evalNat V)).comp (MonoidHom.snd _ _)

omit [Subsingleton Y] in
/-- The value of `chiMap`. -/
lemma chiMap_apply (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) (V : Y.Opens) (a) :
    chiMap L ψ V a = unitLift L V a.1 * piElt L ψ V ^ (evalNat V a.2).toAdd := rfl

include hp in
/-- The map `M → L` as a morphism of log structures. -/
noncomputable def chiHom (L : Y.LogStructure)
    (ψ : Scheme.Hom.LogMap g L ((SZp p).canonicalLogStructure p)) : (logPoint Y).Hom L where
  hom :=
    { app V := CommMonCat.ofHom (chiMap L ψ V.unop)
      naturality V W i := CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
        change chiMap L ψ W.unop ((logPointMonoid Y).map i a) =
          L.monoid.map i (chiMap L ψ V.unop a)
        by_cases hW : Nonempty W.unop
        · rw [chiMap_apply]
          erw [chiMap_apply]
          rw [map_mul, map_pow, piElt_res L ψ i]
          change _ * _ ^ (evalNat W.unop (restrictNat Y (leOfHom i.unop) a.2)).toAdd = _
          rw [evalNat_restrictNat]
          congr 1
          refine (eq_unitLift L ?_).symm
          rw [α_map_apply, α_unitLift]
          rfl
        · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hW)).elim _ _ }
  comm := NatTrans.ext <| funext fun V ↦ CommMonCat.hom_ext <| MonoidHom.ext fun a ↦ by
    change (L.α.app V).hom (chiMap L ψ V.unop a) = ((logPointα Y).app (op V.unop)).hom a
    erw [logPointα_apply, chiMap_apply]
    rw [map_mul, map_pow, α_unitLift, α_piElt hp]
    by_cases hV : Nonempty V.unop
    · rw [eq_constNat_evalNat V.unop a.2, zeroPow_constNat, evalNat_constNat]
    · exact @Subsingleton.elim _ (subsingleton_Γ_of_isEmpty Y (not_nonempty_iff.mp hV)) _ _

omit [Subsingleton Y] in
/-- Morphisms of log structures are determined by their underlying maps. -/
lemma logStructureHom_ext {L L' : Y.LogStructure} {χ χ' : L.Hom L'} (h : χ.hom = χ'.hom) :
    χ = χ' := by
  cases χ; cases χ'; cases h; rfl

include hg hp in
/-- The log map `M_{Spec ℤ_p} → g_* M` is strict: `M` is the pullback log structure `g*M`. -/
theorem specialLogMap_isStrict : (specialLogMap p g hg hp).IsStrict := by
  intro L ψ
  refine ⟨chiHom hp L ψ, ?_, fun χ' hχ' ↦ ?_⟩
  · refine NatTrans.ext <| funext fun U ↦ CommMonCat.hom_ext <| MonoidHom.ext fun m ↦ ?_
    change (ψ.hom.app U).hom m = chiMap L ψ (g ⁻¹ᵁ U.unop) (specialMap p g U.unop m)
    by_cases hU : sZp p ∈ U.unop
    · by_cases hY : Nonempty (g ⁻¹ᵁ U.unop)
      · set w := (decomp p (toNZD p U.unop hU m)).1
        set k := (decomp p (toNZD p U.unop hU m)).2
        have hw : IsUnit ((SZp p).presheaf.map (homOfLE le_top : U.unop ⟶ ⊤).op
            ((Scheme.ΓSpecIso (.of ℤ_[p])).inv.hom (w : ℤ_[p]))) :=
          (w.isUnit.map _).map _
        let ŵ : ((SZp p).canonicalLogStructure p).monoid.obj U :=
          (⟨_, le_of_le_of_eq inf_le_left ((SZp p).basicOpen_of_isUnit hw).symm⟩ :
            (SZp p).canonicalLogSubmonoid p U.unop)
        let pU : ((SZp p).canonicalLogStructure p).monoid.obj U :=
          ((SZp p).canonicalLogMonoid p).map (homOfLE le_top : U.unop ⟶ ⊤).op (pSection p)
        have hm : m = ŵ * pU ^ k.toAdd := by
          refine Subtype.ext ((canonical_decomp p U.unop hU m).trans ?_)
          change _ = _ * ((SZp p).presheaf.map _).hom ((p : ℕ) : Γ(SZp p, ⊤)) ^ _
          rw [map_natCast]
        erw [specialMap_of_mem p g _ hU, chiMap_apply]
        rw [evalNat_constNat]
        refine (congrArg (ψ.hom.app U).hom hm).trans ?_
        rw [map_mul, map_pow]
        congr 1
        · refine eq_unitLift L ?_
          rw [ψ.comm]
          exact app_res_top p g U.unop _
        · congr 1
          exact ConcreteCategory.congr_hom (ψ.hom.naturality (homOfLE le_top).op) (pSection p)
      · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hY)).elim _ _
    · exact (subsingleton_logStructure_of_isEmpty Y L (isEmpty_preimage hg hU)).elim _ _
  · refine logStructureHom_ext (NatTrans.ext <| funext fun V ↦ CommMonCat.hom_ext <|
      MonoidHom.ext fun a ↦ ?_)
    change (χ'.hom.app V).hom a = chiMap L ψ V.unop a
    by_cases hV : Nonempty V.unop
    · let a1 : (logPointMonoid Y).obj (op V.unop) := (a.1, 1)
      have ha : a = a1 * ((logPointMonoid Y).map (homOfLE (le_preimage_top p g V.unop)).op
          (specialMap p g ⊤ (pSection p))) ^ (evalNat V.unop a.2).toAdd := by
        rw [specialMap_pSection]
        refine Prod.ext ?_ ?_
        · change a.1 = a.1 * (Units.map _ 1) ^ _
          rw [map_one, one_pow, mul_one]
        · change a.2 = 1 * (restrictNat Y (le_preimage_top p g V.unop) (constNat _ (.ofAdd 1))) ^ _
          rw [one_mul]
          conv_lhs => rw [eq_constNat_evalNat V.unop a.2]
          apply Multiplicative.toAdd.injective
          funext y
          simp only [toAdd_pow, Pi.smul_apply, smul_eq_mul]
          change _ = _ * 1
          rw [mul_one]
          rfl
      refine (congrArg (χ'.hom.app V).hom ha).trans ?_
      erw [map_mul, map_pow]
      erw [chiMap_apply]
      congr 1
      · refine eq_unitLift L ?_
        have := ConcreteCategory.congr_hom (NatTrans.congr_app χ'.comm V) a1
        erw [this, logPointα_apply]
        simp [a1]
      · congr 1
        have h1 := ConcreteCategory.congr_hom
          (χ'.hom.naturality (homOfLE (le_preimage_top p g V.unop)).op)
          (specialMap p g ⊤ (pSection p))
        have h2 : (ψ.hom.app (op ⊤)).hom (pSection p) =
            (χ'.hom.app (op (g ⁻¹ᵁ ⊤))).hom (specialMap p g ⊤ (pSection p)) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hχ' (op ⊤)) (pSection p)
        refine h1.trans ?_
        rw [piElt, h2]
        rfl
    · exact (subsingleton_logStructure_of_isEmpty Y L (not_nonempty_iff.mp hV)).elim _ _

end Strict

section Model

variable (p : ℕ) [Fact p.Prime]

instance : IsIso (integralModel p).hom := inferInstanceAs (IsIso (𝟙 _))

instance subsingleton_specialFibre : Subsingleton (specialFibre p) := by
  refine ⟨fun x y ↦ ?_⟩
  let e := asIso (pullback.snd (integralModel p).hom
    (Spec.map (CommRingCat.ofHom (IsLocalRing.residue ℤ_[p]))))
  rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y]
  exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum (IsLocalRing.ResidueField ℤ_[p])) _ _)

/-- The log special fibre of `Spec ℤ_p`: the standard log point `(Spec 𝔽_p, 𝔽_p^× ⊕ ℕ)`. -/
noncomputable def logSpecialFibre : (integralModel p).LogSpecialFibre p where
  logStructure := logPoint (specialFibre p)
  logMap := specialLogMap p (fibreFst p) (fst_specialFibre p) (natCast_specialFibre p)
  isStrict := specialLogMap_isStrict (fst_specialFibre p) (natCast_specialFibre p)

end Model

end LogSpecialFibrePrep

/-- The standard log point `(Spec 𝔽₂, 𝔽₂^× ⊕ ℕ)` as the log special fibre `X_log,k` of the model
`Spec ℤ₂` of `X = Spec ℚ₂` (Fontaine §6.2.4: the underlying scheme of `(Spec O_K)_log,k` is
`Spec k`), with its strict log map to `(Spec ℤ₂)_log`. Its monoid `𝔽₂^× × ℕ` is not a group.
Catalogue: nt-con-the-log-special-fibre-x-log-k-of-a-log-smooth-integral-model. -/
noncomputable def standardLogPoint_prepWitness :
    (LogSpecialFibrePrep.integralModel 2).LogSpecialFibre 2 :=
  LogSpecialFibrePrep.logSpecialFibre 2

end AlgebraicGeometry
