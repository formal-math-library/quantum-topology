import Canon.AlgebraicGeometry.DModule.Crystal
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Functor

/-!
# Comparing systems of exceptional inverse images

Let `sh` and `sh'` be two systems of exceptional inverse images. A comparison for `f` is an
isomorphism of the two pullback functors along `f`. Comparisons can be composed (`Comparison.comp`),
and there are canonical ones for finite and for étale maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas.UpperShriek

variable {A B C D : CommRingCat.{u}}

theorem iso_trans_symm_eq {K : Type*} [Category K] {X X' Y Y' P Q : K} {c : X ≅ P} {c' : X' ≅ P}
    {b : Y ≅ Q} {b' : Y' ≅ Q} {e : X ≅ Y} {e' : X' ≅ Y'}
    (h : c.symm ≪≫ e ≪≫ b = c'.symm ≪≫ e' ≪≫ b') :
    c ≪≫ c'.symm = e ≪≫ (b ≪≫ b'.symm) ≪≫ e'.symm := by
  have h' : e.hom ≫ b.hom = c.hom ≫ c'.inv ≫ e'.hom ≫ b'.hom :=
    (Iso.inv_comp_eq c).1 (congrArg Iso.hom h)
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h', b'.hom_inv_id_assoc, e'.hom_inv_id, Category.comp_id]

/-- A quasi-finite ring map of finite type. -/
class IsQuasiFinite (f : A ⟶ B) : Prop where
  quasiFinite : f.hom.QuasiFinite
  finiteType : f.hom.FiniteType

instance (f : A ⟶ B) (g : B ⟶ C) [hf : IsQuasiFinite f] [hg : IsQuasiFinite g] :
    IsQuasiFinite (f ≫ g) :=
  ⟨hg.quasiFinite.comp hf.quasiFinite, hg.finiteType.comp hf.finiteType⟩

instance : IsQuasiFinite (𝟙 A) :=
  ⟨.of_finite (.id _), .id _⟩

variable (sh sh' : CommRingCat.UpperShriek.{u})

/-- The pullback along `f`. -/
abbrev pull [IsNoetherianRing A] (f : A ⟶ B) [hf : IsQuasiFinite f] :
    ModuleCat.{u} A ⥤ ModuleCat.{u} B :=
  sh.functor f hf.quasiFinite hf.finiteType

theorem pull_congr [IsNoetherianRing A] {f g : A ⟶ B} [IsQuasiFinite f] [IsQuasiFinite g]
    (h : f = g) : pull sh f = pull sh g := by
  subst h
  rfl

/-- The composition isomorphism. -/
abbrev pullComp [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B) (g : B ⟶ C)
    [hf : IsQuasiFinite f] [hg : IsQuasiFinite g] : pull sh (f ≫ g) ≅ pull sh f ⋙ pull sh g :=
  sh.compIso f g hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType

/-- An isomorphism between the pullbacks along `f` of the two systems. -/
abbrev Comparison [IsNoetherianRing A] (f : A ⟶ B) [IsQuasiFinite f] : Type _ :=
  pull sh f ≅ pull sh' f

@[reassoc]
theorem pullComp_assoc [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C] (f : A ⟶ B)
    (g : B ⟶ C) (h : C ⟶ D) [hf : IsQuasiFinite f] [hg : IsQuasiFinite g] [hh : IsQuasiFinite h]
    (M : ModuleCat.{u} A) :
    (pullComp sh (f ≫ g) h).hom.app M ≫ (pull sh h).map ((pullComp sh f g).hom.app M) =
      (pullComp sh f (g ≫ h)).hom.app M ≫ (pullComp sh g h).hom.app ((pull sh f).obj M) :=
  congr(($(sh.compIso_assoc f g h hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType
    hh.quasiFinite hh.finiteType)).hom.app M)

@[reassoc]
theorem pullComp_assoc_inv [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C]
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) [hf : IsQuasiFinite f] [hg : IsQuasiFinite g]
    [hh : IsQuasiFinite h] (M : ModuleCat.{u} A) :
    (pull sh h).map ((pullComp sh f g).inv.app M) ≫ (pullComp sh (f ≫ g) h).inv.app M =
      (pullComp sh g h).inv.app ((pull sh f).obj M) ≫ (pullComp sh f (g ≫ h)).inv.app M :=
  congr(($(sh.compIso_assoc f g h hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType
    hh.quasiFinite hh.finiteType)).inv.app M)

variable {sh sh'}

namespace Comparison

/-- A comparison for an equal map. -/
def cast [IsNoetherianRing A] {f g : A ⟶ B} [IsQuasiFinite f] [IsQuasiFinite g]
    (α : Comparison sh sh' f) (h : f = g) : Comparison sh sh' g :=
  eqToIso (pull_congr sh h.symm) ≪≫ α ≪≫ eqToIso (pull_congr sh' h)

/-- The composition of comparisons. -/
def comp [IsNoetherianRing A] [IsNoetherianRing B] {f : A ⟶ B} {g : B ⟶ C} [IsQuasiFinite f]
    [IsQuasiFinite g] (α : Comparison sh sh' f) (β : Comparison sh sh' g) :
    Comparison sh sh' (f ≫ g) :=
  pullComp sh f g ≪≫ Functor.isoWhiskerRight α (pull sh g) ≪≫
    Functor.isoWhiskerLeft (pull sh' f) β ≪≫ (pullComp sh' f g).symm

theorem comp_hom_app [IsNoetherianRing A] [IsNoetherianRing B] {f : A ⟶ B} {g : B ⟶ C}
    [IsQuasiFinite f] [IsQuasiFinite g] (α : Comparison sh sh' f) (β : Comparison sh sh' g)
    (M : ModuleCat.{u} A) : (α.comp β).hom.app M = (pullComp sh f g).hom.app M ≫
      (pull sh g).map (α.hom.app M) ≫ β.hom.app ((pull sh' f).obj M) ≫
        (pullComp sh' f g).inv.app M := rfl

theorem comp_assoc [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing C] {f : A ⟶ B}
    {g : B ⟶ C} {h : C ⟶ D} [IsQuasiFinite f] [IsQuasiFinite g] [IsQuasiFinite h]
    (α : Comparison sh sh' f) (β : Comparison sh sh' g) (γ : Comparison sh sh' h) :
    (α.comp β).comp γ = α.comp (β.comp γ) := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  refine (comp_hom_app (α.comp β) γ M).trans (Eq.trans ?_ (comp_hom_app α (β.comp γ) M).symm)
  rw [comp_hom_app, comp_hom_app]
  simp only [Functor.map_comp, Category.assoc]
  rw [pullComp_assoc_assoc, γ.hom.naturality_assoc, pullComp_assoc_inv,
    (pullComp sh g h).hom.naturality_assoc]
  rfl

/-- Comparisons given by common descriptions `P`, `Q`, `R` of the pullbacks compose if the
descriptions are compatible with composition. -/
theorem comp_eq [IsNoetherianRing A] [IsNoetherianRing B] {f : A ⟶ B} {g : B ⟶ C}
    [IsQuasiFinite f] [IsQuasiFinite g] {P : ModuleCat.{u} A ⥤ ModuleCat.{u} B}
    {Q : ModuleCat.{u} B ⥤ ModuleCat.{u} C} {R : ModuleCat.{u} A ⥤ ModuleCat.{u} C}
    {a : pull sh f ≅ P} {a' : pull sh' f ≅ P} {b : pull sh g ≅ Q} {b' : pull sh' g ≅ Q}
    {c : pull sh (f ≫ g) ≅ R} {c' : pull sh' (f ≫ g) ≅ R} {d : R ≅ P ⋙ Q}
    (h : pullComp sh f g ≪≫ Functor.isoWhiskerRight a _ ≪≫ Functor.isoWhiskerLeft _ b = c ≪≫ d)
    (h' : pullComp sh' f g ≪≫ Functor.isoWhiskerRight a' _ ≪≫ Functor.isoWhiskerLeft _ b' =
      c' ≪≫ d) :
    comp (a ≪≫ a'.symm) (b ≪≫ b'.symm) = c ≪≫ c'.symm := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  have h1 : (pullComp sh f g).hom.app M ≫ (pull sh g).map (a.hom.app M) ≫ b.hom.app (P.obj M) =
      c.hom.app M ≫ d.hom.app M := congr(($h).hom.app M)
  have h2 : (b'.inv.app (P.obj M) ≫ (pull sh' g).map (a'.inv.app M)) ≫
      (pullComp sh' f g).inv.app M = d.inv.app M ≫ c'.inv.app M := congr(($h').inv.app M)
  rw [comp_hom_app]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc]
  rw [b.hom.naturality_assoc, b'.inv.naturality_assoc, reassoc_of% h1,
    ← Category.assoc (b'.inv.app _), h2, d.hom_inv_id_app_assoc]

section

variable (sh sh') [IsNoetherianRing A] [IsNoetherianRing B] (f : A ⟶ B) (g : B ⟶ C)
  [hf : IsQuasiFinite f] [hg : IsQuasiFinite g]

/-- The comparison for a finite map. -/
def ofFinite (h : f.hom.Finite) : Comparison sh sh' f :=
  sh.finiteIso f hf.quasiFinite hf.finiteType h ≪≫
    (sh'.finiteIso f hf.quasiFinite hf.finiteType h).symm

/-- The comparison for an étale map. -/
def ofEtale (h : f.hom.Etale) : Comparison sh sh' f :=
  sh.etaleIso f hf.quasiFinite hf.finiteType h ≪≫
    (sh'.etaleIso f hf.quasiFinite hf.finiteType h).symm

theorem ofFinite_comp (h : f.hom.Finite) (h' : g.hom.Finite) :
    (ofFinite sh sh' f h).comp (ofFinite sh sh' g h') = ofFinite sh sh' (f ≫ g) (h'.comp h) :=
  comp_eq (sh.compIso_finite f g hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType h h')
    (sh'.compIso_finite f g hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType h h')

theorem ofEtale_comp (h : f.hom.Etale) (h' : g.hom.Etale) :
    (ofEtale sh sh' f h).comp (ofEtale sh sh' g h') =
      ofEtale sh sh' (f ≫ g) (RingHom.Etale.stableUnderComposition _ _ h h') :=
  comp_eq (sh.compIso_etale f g hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType h h')
    (sh'.compIso_etale f g hf.quasiFinite hf.finiteType hg.quasiFinite hg.finiteType h h')

end

section

variable [IsNoetherianRing A] [IsNoetherianRing B]

variable (sh) in
/-- The pullback along the identity is isomorphic to the identity. -/
def pullId : pull sh (𝟙 A) ≅ 𝟭 _ :=
  sh.etaleIso (𝟙 A) _ _ (.of_bijective Function.bijective_id) ≪≫ ModuleCat.extendScalarsId A

omit [IsNoetherianRing B] in
/-- Composition with a comparison for the identity is injective. -/
theorem comp_left_cancel {α : Comparison sh sh' (𝟙 A)} {g : A ⟶ B} [IsQuasiFinite g]
    {β β' : Comparison sh sh' g} (h : α.comp β = α.comp β') : β = β' := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  have h1 : β.hom.app ((pull sh' (𝟙 A)).obj M) = β'.hom.app ((pull sh' (𝟙 A)).obj M) := by
    have := congr(($h).hom.app M)
    rwa [comp_hom_app, comp_hom_app, cancel_epi, cancel_epi, cancel_mono] at this
  exact (cancel_epi ((pull sh g).map ((pullId sh').hom.app M))).1
    ((β.hom.naturality _).trans ((congrArg (· ≫ _) h1).trans (β'.hom.naturality _).symm))

/-- Composition with a comparison for the identity is injective. -/
theorem comp_right_cancel {α : Comparison sh sh' (𝟙 B)} {f : A ⟶ B} [IsQuasiFinite f]
    {β β' : Comparison sh sh' f} (h : β.comp α = β'.comp α) : β = β' := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  have h1 : (pull sh (𝟙 B)).map (β.hom.app M) = (pull sh (𝟙 B)).map (β'.hom.app M) := by
    have := congr(($h).hom.app M)
    rwa [comp_hom_app, comp_hom_app, cancel_epi, cancel_mono] at this
  have h2 (γ : (pull sh f).obj M ⟶ (pull sh' f).obj M) : γ =
      (pullId sh).inv.app _ ≫ (pull sh (𝟙 B)).map γ ≫ (pullId sh).hom.app _ := by
    rw [(pullId sh).hom.naturality, (pullId sh).inv_hom_id_app_assoc]
    rfl
  rw [h2 (β.hom.app M), h1, ← h2]

variable (sh sh') in
theorem ofFinite_id_comp_ofFinite_id (h : (𝟙 A : A ⟶ A).hom.Finite) :
    (ofFinite sh sh' (𝟙 A) h).comp (ofFinite sh sh' (𝟙 A) h) = ofFinite sh sh' (𝟙 A) h :=
  ofFinite_comp sh sh' (𝟙 A) (𝟙 A) h h

variable (sh sh') in
theorem ofEtale_id_comp_ofEtale_id (h : (𝟙 A : A ⟶ A).hom.Etale) :
    (ofEtale sh sh' (𝟙 A) h).comp (ofEtale sh sh' (𝟙 A) h) = ofEtale sh sh' (𝟙 A) h :=
  ofEtale_comp sh sh' (𝟙 A) (𝟙 A) h h

omit [IsNoetherianRing B] in
theorem ofFinite_id_comp {g : A ⟶ B} [IsQuasiFinite g] (h : (𝟙 A : A ⟶ A).hom.Finite)
    (β : Comparison sh sh' g) : (ofFinite sh sh' (𝟙 A) h).comp β = β :=
  comp_left_cancel ((comp_assoc _ _ _).symm.trans
    (congrArg (comp · β) (ofFinite_id_comp_ofFinite_id sh sh' h)))

theorem comp_ofEtale_id {f : A ⟶ B} [IsQuasiFinite f] (h : (𝟙 B : B ⟶ B).hom.Etale)
    (β : Comparison sh sh' f) : β.comp (ofEtale sh sh' (𝟙 B) h) = β :=
  comp_right_cancel ((comp_assoc _ _ _).trans
    (congrArg (comp β) (ofEtale_id_comp_ofEtale_id sh sh' h)))

variable (sh sh') in
theorem ofFinite_id_eq_ofEtale_id (h : (𝟙 A : A ⟶ A).hom.Finite) (h' : (𝟙 A : A ⟶ A).hom.Etale) :
    ofFinite sh sh' (𝟙 A) h = ofEtale sh sh' (𝟙 A) h' :=
  (comp_ofEtale_id h' (ofFinite sh sh' (𝟙 A) h)).symm.trans
    (ofFinite_id_comp h (ofEtale sh sh' (𝟙 A) h'))

theorem comp_ofFinite_id {f : A ⟶ B} [IsQuasiFinite f] (h : (𝟙 B : B ⟶ B).hom.Finite)
    (β : Comparison sh sh' f) : β.comp (ofFinite sh sh' (𝟙 B) h) = β := by
  rw [ofFinite_id_eq_ofEtale_id sh sh' h (.of_bijective Function.bijective_id), comp_ofEtale_id]

end

section

variable {A' B' : CommRingCat.{u}} [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing A']
  {f : A ⟶ B} {u : A ⟶ A'} {u' : B ⟶ B'} {f' : A' ⟶ B'}
  [q₁ : IsQuasiFinite f] [q₂ : IsQuasiFinite u] [q₃ : IsQuasiFinite u'] [q₄ : IsQuasiFinite f']

variable (sh) in
/-- The base change isomorphism of a system of exceptional inverse images. -/
def baseChange (w : f ≫ u' = u ≫ f') (hf : f.hom.Finite) (hu' : u'.hom.Etale) (hu : u.hom.Etale)
    (hf' : f'.hom.Finite) : ModuleCat.coextendScalars f.hom ⋙ ModuleCat.extendScalars u'.hom ≅
      ModuleCat.extendScalars u.hom ⋙ ModuleCat.coextendScalars f'.hom :=
  (pullComp sh f u' ≪≫ Functor.isoWhiskerRight (sh.finiteIso f _ _ hf) _ ≪≫
      Functor.isoWhiskerLeft _ (sh.etaleIso u' _ _ hu')).symm ≪≫ eqToIso (pull_congr sh w) ≪≫
    pullComp sh u f' ≪≫ Functor.isoWhiskerRight (sh.etaleIso u _ _ hu) _ ≪≫
      Functor.isoWhiskerLeft _ (sh.finiteIso f' _ _ hf')

open ChangeOfRings in
variable (sh) in
theorem baseChange_hom_app (h : IsPushout f u u' f') (hf : f.hom.Finite) (hu' : u'.hom.Etale)
    (hu : u.hom.Etale) (hf' : f'.hom.Finite) (M : ModuleCat.{u} A)
    (φ : (ModuleCat.coextendScalars f.hom).obj M) (b : B) :
    ModuleCat.CoextendScalars.equiv f'.hom _
      ((baseChange sh h.w hf hu' hu hf').hom.app M ((1 : B') ⊗ₜ[B, u'.hom] φ)) (u'.hom b : B') =
      (1 : A') ⊗ₜ[A, u.hom] φ b := by
  refine Eq.trans ?_ (sh.compIso_baseChange h q₁.quasiFinite q₁.finiteType q₂.quasiFinite
    q₂.finiteType q₃.quasiFinite q₃.finiteType q₄.quasiFinite q₄.finiteType hf hu hu' hf' M φ b)
  have h1 : (sh.etaleIso u' q₃.quasiFinite q₃.finiteType hu').inv.app _ ((1 : B') ⊗ₜ[B, u'.hom]
      (sh.finiteIso f q₁.quasiFinite q₁.finiteType hf).inv.app M φ) =
      (pull sh u').map ((sh.finiteIso f q₁.quasiFinite q₁.finiteType hf).inv.app M)
        ((sh.etaleIso u' q₃.quasiFinite q₃.finiteType hu').inv.app _ ((1 : B') ⊗ₜ[B, u'.hom] φ)) :=
    congr($((sh.etaleIso u' q₃.quasiFinite q₃.finiteType hu').inv.naturality
      ((sh.finiteIso f q₁.quasiFinite q₁.finiteType hf).inv.app M)) ((1 : B') ⊗ₜ[B, u'.hom] φ))
  rw [h1]
  have h2 (z : (pull sh f').obj ((pull sh u).obj M)) :
      (sh.finiteIso f' q₄.quasiFinite q₄.finiteType hf').hom.app _ ((pull sh f').map
        ((sh.etaleIso u q₂.quasiFinite q₂.finiteType hu).hom.app M) z) =
      (ModuleCat.coextendScalars f'.hom).map
        ((sh.etaleIso u q₂.quasiFinite q₂.finiteType hu).hom.app M)
          ((sh.finiteIso f' q₄.quasiFinite q₄.finiteType hf').hom.app _ z) :=
    congr($((sh.finiteIso f' q₄.quasiFinite q₄.finiteType hf').hom.naturality
      ((sh.etaleIso u q₂.quasiFinite q₂.finiteType hu).hom.app M)) z)
  refine (congrArg (fun ψ => ModuleCat.CoextendScalars.equiv f'.hom _ ψ (u'.hom b : B'))
    (h2 _)).trans ?_
  have h3 : (eqToIso (pull_congr sh h.w)).hom.app M = eqToHom (congrArg (·.obj M)
    (pull_congr sh h.w)) := eqToHom_app (pull_congr sh h.w) M
  exact congrArg (fun k : (pull sh (f ≫ u')).obj M ⟶ (pull sh (u ≫ f')).obj M =>
    (sh.etaleIso u q₂.quasiFinite q₂.finiteType hu).hom.app M (ModuleCat.CoextendScalars.equiv
      f'.hom _ ((sh.finiteIso f' q₄.quasiFinite q₄.finiteType hf').hom.app _
        ((pullComp sh u f').hom.app M (k _))) (u'.hom b : B'))) h3

omit q₁ q₂ q₃ q₄ [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing A'] in
theorem coextendScalars_ext (h : IsPushout f u u' f') {N : ModuleCat.{u} A'}
    {φ ψ : (ModuleCat.coextendScalars f'.hom).obj N}
    (hφ : ∀ b : B, ModuleCat.CoextendScalars.equiv f'.hom N φ (u'.hom b : B') =
      ModuleCat.CoextendScalars.equiv f'.hom N ψ (u'.hom b : B')) : φ = ψ := by
  let := f.hom.toAlgebra
  let := u.hom.toAlgebra
  let := u'.hom.toAlgebra
  let := f'.hom.toAlgebra
  let := (u ≫ f').hom.toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : IsScalarTower A B B' := .of_algebraMap_eq' (congrArg CommRingCat.Hom.hom h.w).symm
  have : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.1 h
  have key (t : B') : coextendLinear f' φ t = coextendLinear f' ψ t := by
    obtain ⟨n, s, b, rfl⟩ := exists_sum_smul_algebraMap (A := A) (S := B) (B := A') t
    simp only [map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (s i • ·) (hφ (b i))
  exact ModuleCat.CoextendScalars.ext (LinearMap.ext key)

variable (sh sh') in
/-- The base change isomorphism does not depend on the system of exceptional inverse images. -/
theorem baseChange_eq (h : IsPushout f u u' f') (hf : f.hom.Finite) (hu' : u'.hom.Etale)
    (hu : u.hom.Etale) (hf' : f'.hom.Finite) :
    baseChange sh h.w hf hu' hu hf' = baseChange sh' h.w hf hu' hu hf' := by
  refine Iso.ext (NatTrans.ext (funext fun M => ModuleCat.ExtendScalars.hom_ext fun φ => ?_))
  exact coextendScalars_ext h fun b => (baseChange_hom_app sh h hf hu' hu hf' M φ b).trans
    (baseChange_hom_app sh' h hf hu' hu hf' M φ b).symm

variable (sh sh') in
/-- Comparisons for finite and étale maps are compatible with base change. -/
theorem comp_baseChange (h : IsPushout f u u' f') (hf : f.hom.Finite) (hu' : u'.hom.Etale)
    (hu : u.hom.Etale) (hf' : f'.hom.Finite) :
    (ofFinite sh sh' f hf).comp (ofEtale sh sh' u' hu') =
      ((ofEtale sh sh' u hu).comp (ofFinite sh sh' f' hf')).cast h.w.symm := by
  have h1 := baseChange_eq sh sh' h hf hu' hu hf'
  have h2 := comp_eq (f := f) (g := u') (a := sh.finiteIso f _ _ hf) (a' := sh'.finiteIso f _ _ hf)
    (b := sh.etaleIso u' _ _ hu') (b' := sh'.etaleIso u' _ _ hu') (d := Iso.refl _)
    (Iso.trans_refl _).symm (Iso.trans_refl _).symm
  have h3 := comp_eq (f := u) (g := f') (a := sh.etaleIso u _ _ hu) (a' := sh'.etaleIso u _ _ hu)
    (b := sh.finiteIso f' _ _ hf') (b' := sh'.finiteIso f' _ _ hf') (d := Iso.refl _)
    (Iso.trans_refl _).symm (Iso.trans_refl _).symm
  exact h2.trans ((iso_trans_symm_eq h1).trans (congrArg (cast · h.w.symm) h3).symm)

end

end Comparison

end ComplementaryLemmas.UpperShriek
