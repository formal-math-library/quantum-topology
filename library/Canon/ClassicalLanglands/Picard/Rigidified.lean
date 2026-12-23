import Canon.ClassicalLanglands.Picard.LineBundle
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Rigidified line bundles

For a scheme `X` over `B` with a section `x`, a line bundle on `X ×_B S` rigidified along `x` is
a line bundle with a trivialisation of its restriction to `S` along `x × S`. Their isomorphism
classes form a presheaf on schemes over `B`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}}

/-- Adjoints along a composite morphism. -/
lemma homEquiv_pullbackComp_inv (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {P : X.Modules}
    (h : (pullback f).obj ((pullback g).obj M) ⟶ P) :
    (pullbackPushforwardAdjunction (f ≫ g)).homEquiv M P ((pullbackComp f g).inv.app M ≫ h) =
      (pullbackPushforwardAdjunction g).homEquiv M _
        ((pullbackPushforwardAdjunction f).homEquiv _ P h) ≫ (pushforwardComp f g).hom.app P := by
  have := homEquiv_pullbackComp_inv_comp f g (𝟙 ((pullback g).obj M)) h
  rw [CategoryTheory.Functor.map_id] at this
  refine (congrArg (fun q => (pullbackPushforwardAdjunction (f ≫ g)).homEquiv M P
    ((pullbackComp f g).inv.app M ≫ q)) (Category.id_comp h).symm).trans (this.trans ?_)
  rw [← Category.assoc, ← Adjunction.homEquiv_naturality_right, Category.id_comp]

/-- Adjoints along a composite morphism, in the other direction. -/
lemma homEquiv_pullbackComp_hom (f : X ⟶ Y) (g : Y ⟶ Z) {M : Z.Modules} {P : X.Modules}
    (h : (pullback (f ≫ g)).obj M ⟶ P) :
    (pullbackPushforwardAdjunction g).homEquiv M _
        ((pullbackPushforwardAdjunction f).homEquiv _ P ((pullbackComp f g).hom.app M ≫ h)) =
      (pullbackPushforwardAdjunction (f ≫ g)).homEquiv M P h ≫
        (pushforwardComp f g).inv.app P := by
  have := homEquiv_pullbackComp_inv f g ((pullbackComp f g).hom.app M ≫ h)
  rw [Iso.inv_hom_id_app_assoc] at this
  rw [this, Category.assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

/-- Adjoints along equal morphisms. -/
lemma homEquiv_pullbackCongr {f g : X ⟶ Y} (e : f = g) {M : Y.Modules} {P : X.Modules}
    (h : (pullback g).obj M ⟶ P) :
    (pullbackPushforwardAdjunction f).homEquiv M P ((pullbackCongr e).hom.app M ≫ h) =
      (pullbackPushforwardAdjunction g).homEquiv M P h ≫ (pushforwardCongr e).inv.app P := by
  subst e
  rw [show (pullbackCongr (Eq.refl f)).hom.app M = 𝟙 _ from rfl, Category.id_comp,
    show (pushforwardCongr (Eq.refl f)).inv.app P = 𝟙 _ from ?_, Category.comp_id]
  ext U
  simp

variable {P Q S T : Scheme.{u}}

/-- A trivialisation of `s^*L` gives, through a commutative square `s' ≫ m = f ≫ s`, a
trivialisation of `s'^*(m^*L)`. -/
noncomputable def pullbackTrivialisation {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) {L : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf) :
    (pullback s').obj ((pullback m).obj L) ≅ SheafOfModules.unit T.ringCatSheaf :=
  (pullbackComp s' m).app L ≪≫ (pullbackCongr h).app L ≪≫
    ((pullbackComp f s).app L).symm ≪≫ (pullback f).mapIso α ≪≫ pullbackUnitIso f

/-- The adjoint of a pulled back trivialisation. -/
lemma homEquiv_pullbackTrivialisation {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) {L : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf) :
    (pullbackPushforwardAdjunction m).homEquiv L _
        ((pullbackPushforwardAdjunction s').homEquiv _ _ (pullbackTrivialisation h α).hom) =
      (pullbackPushforwardAdjunction s).homEquiv L _ α.hom ≫
        (pushforward s).map (unitToPushforward f) ≫ (pushforwardComp f s).hom.app _ ≫
          (pushforwardCongr h).inv.app _ ≫ (pushforwardComp s' m).inv.app _ := by
  refine (homEquiv_pullbackComp_hom s' m ((pullbackCongr h).hom.app L ≫
    (pullbackComp f s).inv.app L ≫ (pullback f).map α.hom ≫ (pullbackUnitIso f).hom)).trans ?_
  refine (congrArg (· ≫ _) ((homEquiv_pullbackCongr h _).trans (congrArg (· ≫ _)
    (homEquiv_pullbackComp_inv_comp f s α.hom (pullbackUnitIso f).hom)))).trans ?_
  refine (congrArg (fun q => ((_ ≫ (pushforward s).map q ≫ _) ≫ _) ≫ _)
    (homEquiv_pullbackUnitIso f)).trans ?_
  simp only [Category.assoc]

/-- Two maps out of an iterated inverse image agree if their adjoints do. -/
lemma hom_ext_homEquiv {m : Y ⟶ Z} {s : X ⟶ Y} {L : Z.Modules} {M : X.Modules}
    {a b : (pullback s).obj ((pullback m).obj L) ⟶ M}
    (h : (pullbackPushforwardAdjunction m).homEquiv L _
        ((pullbackPushforwardAdjunction s).homEquiv _ M a) =
      (pullbackPushforwardAdjunction m).homEquiv L _
        ((pullbackPushforwardAdjunction s).homEquiv _ M b)) : a = b :=
  ((pullbackPushforwardAdjunction s).homEquiv _ _).injective
    (((pullbackPushforwardAdjunction m).homEquiv _ _).injective h)

/-- Pulled back trivialisations are natural in the module. -/
lemma pullback_map_pullbackTrivialisation {s : S ⟶ P} {s' : T ⟶ Q} {m : Q ⟶ P} {f : T ⟶ S}
    (h : s' ≫ m = f ≫ s) {L L' : P.Modules} (e : L ⟶ L')
    {α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf}
    {α' : (pullback s).obj L' ≅ SheafOfModules.unit S.ringCatSheaf}
    (he : (pullback s).map e ≫ α'.hom = α.hom) :
    (pullback s').map ((pullback m).map e) ≫ (pullbackTrivialisation h α').hom =
      (pullbackTrivialisation h α).hom := by
  apply hom_ext_homEquiv
  refine ((congrArg _ (Adjunction.homEquiv_naturality_left _ _ _)).trans
    (Adjunction.homEquiv_naturality_left _ _ _)).trans ?_
  refine (congrArg (e ≫ ·) (homEquiv_pullbackTrivialisation h α')).trans ?_
  refine Eq.trans ?_ (homEquiv_pullbackTrivialisation h α).symm
  refine Eq.trans ?_ (congrArg (fun q => (pullbackPushforwardAdjunction s).homEquiv L _ q ≫ _) he)
  refine Eq.trans ?_ (congrArg (· ≫ _) (Adjunction.homEquiv_naturality_left _ _ _).symm)
  exact (Category.assoc _ _ _).symm

/-- Pulling a trivialisation back along an identity changes nothing. -/
lemma pullbackTrivialisation_id {s : S ⟶ P} {m : P ⟶ P} {f : S ⟶ S} (hm : m = 𝟙 P) (hf : f = 𝟙 S)
    (h : s ≫ m = f ≫ s) {L : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf) :
    (pullback s).map ((pullbackCongr hm).hom.app L ≫ (pullbackId P).hom.app L) ≫ α.hom =
      (pullbackTrivialisation h α).hom := by
  subst hm hf
  apply hom_ext_homEquiv
  refine Eq.trans ?_ (homEquiv_pullbackTrivialisation h α).symm
  refine (congrArg _ (Adjunction.homEquiv_naturality_left _ _ _)).trans ?_
  refine (Adjunction.homEquiv_unit _ _ _ _).trans ?_
  simp only [pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app]
  refine (congrArg ((pullbackPushforwardAdjunction (𝟙 P)).unit.app L ≫ ·)
    ((congrArg (pushforward (𝟙 P)).map (congrArg (· ≫ _) (Category.id_comp _))).trans
      (Functor.map_comp _ _ _))).trans ?_
  have hu := unit_conjugateEquiv Adjunction.id (pullbackPushforwardAdjunction (𝟙 P))
    (pullbackId P).hom L
  rw [conjugateEquiv_pullbackId_hom] at hu
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hu.symm).trans ?_)
  refine (congrArg (· ≫ _) (Category.id_comp _)).trans ?_
  refine ((pushforwardId P).inv.naturality
    ((pullbackPushforwardAdjunction s).homEquiv L _ α.hom)).symm.trans ?_
  refine congrArg (((pullbackPushforwardAdjunction s).homEquiv L _ α.hom) ≫ ·) ?_
  ext V a
  exact (ConcreteCategory.congr_hom (S.presheaf.map_id (op (s ⁻¹ᵁ V))) a).symm

/-- Sections pulled back after a restriction to an equal open. -/
lemma app_presheaf_map_eqToHom (g : T ⟶ S) {W W' : S.Opens} {V : T.Opens} (e : W' = W)
    (e₁ : V = g ⁻¹ᵁ W) (e₂ : V = g ⁻¹ᵁ W') (b : Γ(S, W)) :
    T.presheaf.map (eqToHom e₁).op (g.app W b) =
      T.presheaf.map (eqToHom e₂).op (g.app W' (S.presheaf.map (eqToHom e).op b)) := by
  subst e e₁
  simp

/-- Pulling a trivialisation back twice is pulling it back along the composite square. -/
lemma pullbackTrivialisation_comp {R U : Scheme.{u}} {s : S ⟶ P} {s' : T ⟶ Q} {s'' : U ⟶ R}
    {m : Q ⟶ P} {n : R ⟶ Q} {nm : R ⟶ P} {f : T ⟶ S} {g : U ⟶ T} {gf : U ⟶ S}
    (hnm : n ≫ m = nm) (hgf : gf = g ≫ f) (h : s' ≫ m = f ≫ s) (h' : s'' ≫ n = g ≫ s')
    (h'' : s'' ≫ nm = gf ≫ s) {L : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf) :
    (pullback s'').map ((pullbackComp n m).hom.app L ≫ (pullbackCongr hnm).hom.app L) ≫
        (pullbackTrivialisation h'' α).hom =
      (pullbackTrivialisation h' (pullbackTrivialisation h α)).hom := by
  subst hnm hgf
  apply hom_ext_homEquiv
  refine Eq.trans ?_ (homEquiv_pullbackTrivialisation h' _).symm
  refine (congrArg _ (Adjunction.homEquiv_naturality_left _ _ _)).trans ?_
  apply ((pullbackPushforwardAdjunction m).homEquiv L _).injective
  refine Eq.trans ?_ (Adjunction.homEquiv_naturality_right _ _ _).symm
  refine Eq.trans ?_ (congrArg (· ≫ _) (homEquiv_pullbackTrivialisation h α).symm)
  refine (congrArg (fun q => (pullbackPushforwardAdjunction m).homEquiv L _
    ((pullbackPushforwardAdjunction n).homEquiv _ _ q))
    ((congrArg (· ≫ _) (Category.comp_id ((pullbackComp n m).hom.app L))))).trans ?_
  refine (homEquiv_pullbackComp_hom n m _).trans ?_
  refine (congrArg (· ≫ _) (homEquiv_pullbackTrivialisation h'' α)).trans ?_
  simp only [Category.assoc]
  congr 1
  ext V a
  exact app_presheaf_map_eqToHom g (congrArg (fun q => q ⁻¹ᵁ V) h)
    (congrArg (fun q => q ⁻¹ᵁ V) h'') (congrArg (fun q => q ⁻¹ᵁ (m ⁻¹ᵁ V)) h') (f.app _ a)

/-- The same for the isomorphism between the two inverse images. -/
lemma pullbackTrivialisation_comp_iso {R U : Scheme.{u}} {s : S ⟶ P} {s' : T ⟶ Q} {s'' : U ⟶ R}
    {m : Q ⟶ P} {n : R ⟶ Q} {nm : R ⟶ P} {f : T ⟶ S} {g : U ⟶ T} {gf : U ⟶ S}
    (hnm : n ≫ m = nm) (hgf : gf = g ≫ f) (h : s' ≫ m = f ≫ s) (h' : s'' ≫ n = g ≫ s')
    (h'' : s'' ≫ nm = gf ≫ s) {L : P.Modules}
    (α : (pullback s).obj L ≅ SheafOfModules.unit S.ringCatSheaf) :
    (pullback s'').map ((pullbackComp n m).app L ≪≫ (pullbackCongr hnm).app L).hom ≫
        (pullbackTrivialisation h'' α).hom =
      (pullbackTrivialisation h' (pullbackTrivialisation h α)).hom :=
  pullbackTrivialisation_comp hnm hgf h h' h'' α

end Scheme.Modules

variable {B : Scheme.{u}} {X : Over B}

/-- The section `S ⟶ X ×_B S` of the projection given by a section `x` of `X`. -/
noncomputable def sectionAlong (x : 𝟙_ (Over B) ⟶ X) (S : Over B) : S ⟶ X ⊗ S :=
  lift (toUnit S ≫ x) (𝟙 S)

lemma sectionAlong_naturality (x : 𝟙_ (Over B) ⟶ X) {S T : Over B} (f : T ⟶ S) :
    (sectionAlong x T).left ≫ (X ◁ f).left = f.left ≫ (sectionAlong x S).left := by
  rw [← Over.comp_left, ← Over.comp_left]
  congr 1
  apply CartesianMonoidalCategory.hom_ext <;> simp [sectionAlong]

/-- A line bundle on `X ×_B S` rigidified along the section `x` of `X`: a line bundle with a
trivialisation of its restriction along `x × S : S ⟶ X ×_B S`.

See more: standard textbooks -/
structure RigidifiedLineBundle (x : 𝟙_ (Over B) ⟶ X) (S : Over B) where
  /-- The line bundle on `X ×_B S`. -/
  bundle : (X ⊗ S).left.LineBundle
  /-- The trivialisation along `x × S`. -/
  rigidification : (Scheme.Modules.pullback (sectionAlong x S).left).obj bundle.1 ≅
    SheafOfModules.unit S.left.ringCatSheaf

namespace RigidifiedLineBundle

variable {x : 𝟙_ (Over B) ⟶ X} {S T : Over B}

/-- An isomorphism of rigidified line bundles is an isomorphism of line bundles carrying one
trivialisation to the other.

See more: standard textbooks -/
def Isomorphic (L L' : RigidifiedLineBundle x S) : Prop :=
  ∃ e : L.bundle.1 ≅ L'.bundle.1,
    (Scheme.Modules.pullback (sectionAlong x S).left).map e.hom ≫ L'.rigidification.hom =
      L.rigidification.hom

/-- Two line bundles with trivialisations are isomorphic as soon as an isomorphism of modules
carries one trivialisation to the other. -/
lemma isomorphic_mk {M M' : (X ⊗ S).left.Modules}
    (hM : Scheme.Modules.IsInvertible M) (hM' : Scheme.Modules.IsInvertible M')
    {α : (Scheme.Modules.pullback (sectionAlong x S).left).obj M ≅
      SheafOfModules.unit S.left.ringCatSheaf}
    {α' : (Scheme.Modules.pullback (sectionAlong x S).left).obj M' ≅
      SheafOfModules.unit S.left.ringCatSheaf} (e : M ≅ M')
    (he : (Scheme.Modules.pullback (sectionAlong x S).left).map e.hom ≫ α'.hom = α.hom) :
    Isomorphic (x := x) ⟨⟨M, hM⟩, α⟩ ⟨⟨M', hM'⟩, α'⟩ :=
  ⟨e, he⟩

lemma Isomorphic.refl (L : RigidifiedLineBundle x S) : L.Isomorphic L :=
  ⟨Iso.refl _, by rw [Iso.refl_hom, CategoryTheory.Functor.map_id]; exact Category.id_comp _⟩

lemma Isomorphic.symm {L L' : RigidifiedLineBundle x S} (h : L.Isomorphic L') :
    L'.Isomorphic L := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, (congrArg (_ ≫ ·) he.symm).trans ?_⟩
  exact ((Scheme.Modules.pullback (sectionAlong x S).left).mapIso e).inv_hom_id_assoc _

lemma Isomorphic.trans {L L' L'' : RigidifiedLineBundle x S} (h : L.Isomorphic L')
    (h' : L'.Isomorphic L'') : L.Isomorphic L'' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨e', he'⟩ := h'
  refine ⟨e ≪≫ e', ?_⟩
  exact ((congrArg (· ≫ _) ((Scheme.Modules.pullback _).map_comp e.hom e'.hom)).trans
    (Category.assoc _ _ _)).trans ((congrArg (_ ≫ ·) he').trans he)

instance setoid (x : 𝟙_ (Over B) ⟶ X) (S : Over B) : Setoid (RigidifiedLineBundle x S) :=
  ⟨Isomorphic, Isomorphic.refl, Isomorphic.symm, Isomorphic.trans⟩

/-- Inverse image of a rigidified line bundle along `f : T ⟶ S`. -/
noncomputable def pullback (L : RigidifiedLineBundle x S) (f : T ⟶ S) :
    RigidifiedLineBundle x T where
  bundle := (Scheme.LineBundle.pullback (X ◁ f).left).obj L.bundle
  rigidification :=
    Scheme.Modules.pullbackTrivialisation (sectionAlong_naturality x f) L.rigidification

lemma Isomorphic.pullback {L L' : RigidifiedLineBundle x S} (h : L.Isomorphic L') (f : T ⟶ S) :
    (L.pullback f).Isomorphic (L'.pullback f) := by
  obtain ⟨e, he⟩ := h
  exact (isomorphic_mk (L.bundle.2.pullback _) (L'.bundle.2.pullback _)
    ((Scheme.Modules.pullback (X ◁ f).left).mapIso e)
    (Scheme.Modules.pullback_map_pullbackTrivialisation (sectionAlong_naturality x f) e.hom he) :)

lemma pullback_id (L : RigidifiedLineBundle x S) : (L.pullback (𝟙 S)).Isomorphic L := by
  have hm : (X ◁ 𝟙 S).left = 𝟙 (X ⊗ S).left := by
    rw [whiskerLeft_id]
    exact Over.id_left (X ⊗ S)
  exact ⟨(Scheme.Modules.pullbackCongr hm).app _ ≪≫ (Scheme.Modules.pullbackId _).app _,
    Scheme.Modules.pullbackTrivialisation_id hm (Over.id_left S) (sectionAlong_naturality x (𝟙 S))
      L.rigidification⟩

lemma pullback_comp {R : Over B} (L : RigidifiedLineBundle x S) (f : T ⟶ S) (g : R ⟶ T) :
    ((L.pullback f).pullback g).Isomorphic (L.pullback (g ≫ f)) := by
  have hnm : (X ◁ g).left ≫ (X ◁ f).left = (X ◁ (g ≫ f)).left := by
    rw [← Over.comp_left, MonoidalCategory.whiskerLeft_comp]
  exact (isomorphic_mk ((L.bundle.2.pullback _).pullback _) (L.bundle.2.pullback _)
    ((Scheme.Modules.pullbackComp (X ◁ g).left (X ◁ f).left).app L.bundle.1 ≪≫
      (Scheme.Modules.pullbackCongr hnm).app L.bundle.1)
    (Scheme.Modules.pullbackTrivialisation_comp_iso hnm (Over.comp_left _ _ _ g f)
      (sectionAlong_naturality x f) (sectionAlong_naturality x g)
      (sectionAlong_naturality x (g ≫ f)) L.rigidification) :)

end RigidifiedLineBundle

/-- The rigidified Picard functor of a scheme `X` over `B` with a section `x`: to a `B`-scheme `S`
it assigns the isomorphism classes of line bundles on `X ×_B S` trivialised along `x × S`, a
morphism acting by inverse image.

See more: standard textbooks -/
noncomputable def rigidifiedPicard (x : 𝟙_ (Over B) ⟶ X) : (Over B)ᵒᵖ ⥤ Type (u + 1) where
  obj S := Quotient (RigidifiedLineBundle.setoid x S.unop)
  map f := ↾(Quotient.map (fun L => L.pullback f.unop) fun _ _ h => h.pullback f.unop)
  map_id S := by
    ext q
    obtain ⟨L, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound L.pullback_id
  map_comp f g := by
    ext q
    obtain ⟨L, rfl⟩ := Quotient.exists_rep q
    exact Quotient.sound (RigidifiedLineBundle.pullback_comp L f.unop g.unop).symm

end AlgebraicGeometry
