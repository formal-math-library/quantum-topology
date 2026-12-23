import Canon.Lemmas.ComplementaryLemmas.Crystal.LineGerbe
import Canon.Lemmas.ComplementaryLemmas.LineStack.Projection
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Linear

/-!
# Twisted D-crystals on the neutral gerbe
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Scheme Bicategory MonoidalCategory

namespace ComplementaryLemmas.Crystal

variable {k : CommRingCat.{u}} {X : Scheme.{u}} {π : X ⟶ Spec k}
  {F : LocallyDiscrete (X.Crystalline π)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
  (L : LineStack F (crystallineStructurePresheaf X π)) [IsLocallyNoetherian X]
  {sh : CommRingCat.UpperShriek.{u}} (M : DCrystal sh X π)

/-- The pullback along a morphism of the crystalline site. -/
abbrev shriek (sh : CommRingCat.UpperShriek.{u}) {T T' : X.Crystalline π} (φ : T ⟶ T') :
    ModuleCat.{u} T'.obj.ring ⥤ ModuleCat.{u} T.obj.ring :=
  sh.functor φ.hom.ringHom φ.hom.quasiFinite φ.hom.finiteType

/-- The sections of an invertible module. -/
abbrev sections (T : X.Crystalline π) : F.obj ⟨op T⟩ ⥤ ModuleCat.{u} T.obj.ring := L.sec T

variable {T T' : X.Crystalline π} (φ : T ⟶ T') {E : F.obj ⟨op T'⟩}

/-- The pullback of a section. -/
abbrev resSection (m : (sections L T').obj E) : (sections L T).obj (LineStack.pull φ E) :=
  L.res φ E m

variable (E) in
/-- The product with an invertible module commutes with pullbacks. -/
theorem exists_twist : ∃ θ : (sections L T).obj (LineStack.pull φ E) ⊗ M.obj T ≅
      (shriek sh φ).obj ((sections L T').obj E ⊗ M.obj T'), ∀ m,
    tmulLeft (resSection L φ m) ≫ θ.hom = (M.iso φ).hom ≫ (shriek sh φ).map (tmulLeft m) := by
  have ha {M N : ModuleCat.{u} T'.obj.ring} (q q' : M ⟶ N) :
      (shriek sh φ).map (q + q') = (shriek sh φ).map q + (shriek sh φ).map q' :=
    UpperShriek.functor_map_add sh φ.hom.ringHom _ _ q q'
  have h {M N : ModuleCat.{u} T'.obj.ring} (a : T'.obj.ring) (q : M ⟶ N) :
      (shriek sh φ).map (a • q) = φ.hom.ringHom.hom a • (shriek sh φ).map q :=
    UpperShriek.functor_map_smul sh φ.hom.ringHom _ _ a q
  obtain ⟨θ, hθ⟩ := L.exists_projection φ E (shriek sh φ) ha h (M.obj T')
  exact ⟨(Iso.refl ((sections L T).obj (LineStack.pull φ E)) ⊗ᵢ M.iso φ) ≪≫ θ, fun m =>
    congrArg ((M.iso φ).hom ≫ ·) (hθ m)⟩

variable (E) in
/-- The isomorphism of `exists_twist`. -/
def twistIso : (sections L T).obj (LineStack.pull φ E) ⊗ M.obj T ≅
    (shriek sh φ).obj ((sections L T').obj E ⊗ M.obj T') := (exists_twist L M φ E).choose

@[reassoc]
theorem tmulLeft_twistIso (m : (sections L T').obj E) :
    tmulLeft (resSection L φ m) ≫ (twistIso L M φ E).hom =
      (M.iso φ).hom ≫ (shriek sh φ).map (tmulLeft m) := (exists_twist L M φ E).choose_spec m

theorem twistIso_natural {E' : F.obj ⟨op T'⟩} (e : E ⟶ E') :
    (sections L T).map ((F.map φ.op.toLoc).toFunctor.map e) ▷ M.obj T ≫ (twistIso L M φ E').hom =
      (twistIso L M φ E).hom ≫ (shriek sh φ).map ((sections L T').map e ▷ M.obj T') :=
  L.tensor_ext fun m => by
    have h : tmulLeft (resSection L φ m) ≫
        ((sections L T).map ((F.map φ.op.toLoc).toFunctor.map e) ▷ M.obj T) =
        tmulLeft (resSection L φ ((sections L T').map e m)) := congrArg tmulLeft (L.map_res φ e m)
    change tmulLeft (resSection L φ m) ≫ _ ≫ _ = tmulLeft (resSection L φ m) ≫ _ ≫ _
    rw [reassoc_of% h, tmulLeft_twistIso, tmulLeft_twistIso_assoc, ← Functor.map_comp]
    rfl

theorem twistIso_comp {T'' : X.Crystalline π} (ψ : T' ⟶ T'') (E : F.obj ⟨op T''⟩) :
    (twistIso L M (φ ≫ ψ) E).hom ≫ (sh.compIso ψ.hom.ringHom φ.hom.ringHom ψ.hom.quasiFinite
      ψ.hom.finiteType φ.hom.quasiFinite φ.hom.finiteType).hom.app _ =
    (sections L T).map ((F.mapComp ψ.op.toLoc φ.op.toLoc).hom.toNatTrans.app E) ▷ M.obj T ≫
      (twistIso L M φ (LineStack.pull ψ E)).hom ≫ (shriek sh φ).map (twistIso L M ψ E).hom :=
  L.tensor_ext fun m => by
    let Q : (sections L T).obj (LineStack.pull (φ ≫ ψ) E) ⊗ M.obj T ⟶
        (sections L T).obj (LineStack.pull φ (LineStack.pull ψ E)) ⊗ M.obj T :=
      (sections L T).map ((F.mapComp ψ.op.toLoc φ.op.toLoc).hom.toNatTrans.app E) ▷ M.obj T
    have h : tmulLeft (resSection L (φ ≫ ψ) m) ≫ Q =
        tmulLeft (resSection L φ (resSection L ψ m)) := congrArg tmulLeft (L.mapComp_res φ ψ E m)
    change tmulLeft (resSection L (φ ≫ ψ) m) ≫ _ ≫ _ =
      tmulLeft (resSection L (φ ≫ ψ) m) ≫ Q ≫ _ ≫ _
    rw [reassoc_of% h, tmulLeft_twistIso_assoc, tmulLeft_twistIso_assoc, ← Functor.map_comp,
      tmulLeft_twistIso, Functor.map_comp]
    have h2 := congrArg Iso.hom (M.iso_comp φ ψ)
    dsimp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom] at h2
    rw [← reassoc_of% h2]
    exact congrArg ((M.iso (φ ≫ ψ)).hom ≫ ·)
      ((sh.compIso ψ.hom.ringHom φ.hom.ringHom _ _ _ _).hom.naturality (tmulLeft m))

/-- The product of a D-crystal with the invertible modules. -/
def twist : TwistedDCrystal X π sh (gerbe L) where
  obj T := sections L T ⋙ tensorRight (M.obj T)
  map_band T E f := tmulLeft_ext fun m =>
    (congrArg tmulLeft (L.band_apply E f m)).trans (tmulLeft_smul (f : T.obj.ring) m)
  iso φ E := twistIso L M φ E
  iso_natural φ _ _ e := twistIso_natural L M φ e
  iso_comp φ ψ E := twistIso_comp L M φ ψ E

end ComplementaryLemmas.Crystal
