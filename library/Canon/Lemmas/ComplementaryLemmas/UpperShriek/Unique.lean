import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Comparison
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.Determined
import Canon.Lemmas.ComplementaryLemmas.UpperShriek.EpiFactor

/-!
# Exceptional inverse images are unique

Two systems of exceptional inverse images are isomorphic by exactly one isomorphism that is
compatible with composition and with the descriptions on finite and étale maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace ComplementaryLemmas.UpperShriek

variable {A B C D E : CommRingCat.{u}} {sh sh' : CommRingCat.UpperShriek.{u}}

theorem etale_of_isPushout {g : C ⟶ B} {k : C ⟶ E} {l : E ⟶ D} {v : B ⟶ D}
    (h : IsPushout k g l v) (hg : g.hom.Etale) : l.hom.Etale := by
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.Etale.isStableUnderBaseChange
  exact (RingHom.toMorphismProperty RingHom.Etale).of_isPushout h hg

theorem finite_of_isPushout {g : C ⟶ B} {k : C ⟶ E} {l : E ⟶ D} {v : B ⟶ D}
    (h : IsPushout k g l v) (hg : g.hom.Finite) : l.hom.Finite := by
  have := RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2
    RingHom.finite_isStableUnderBaseChange
  exact (RingHom.toMorphismProperty RingHom.Finite).of_isPushout h hg

theorem etale_of_comp {f : A ⟶ B} {g : B ⟶ C} (hf : f.hom.Etale) (h : (f ≫ g).hom.Etale) :
    g.hom.Etale := by
  let := f.hom.toAlgebra
  let := g.hom.toAlgebra
  let := (f ≫ g).hom.toAlgebra
  have : IsScalarTower A B C := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := hf
  have : Algebra.Etale A C := h
  exact Algebra.Etale.of_restrictScalars A B C

theorem flat_of_etale {f : A ⟶ B} (h : f.hom.Etale) : f.hom.Flat := by
  let := f.hom.toAlgebra
  have : Algebra.Etale A B := h
  exact (inferInstance : Module.Flat A B)

theorem isNoetherianRing_of_isQuasiFinite [IsNoetherianRing A] (f : A ⟶ B) [h : IsQuasiFinite f] :
    IsNoetherianRing B := by
  let := f.hom.toAlgebra
  have : Algebra.FiniteType A B := h.finiteType
  exact Algebra.FiniteType.isNoetherianRing A B

namespace Comparison

section

variable [IsNoetherianRing A]

theorem cast_rfl {f : A ⟶ B} [IsQuasiFinite f] (α : Comparison sh sh' f) : α.cast rfl = α := by
  rw [cast, eqToIso_refl, eqToIso_refl, Iso.trans_refl, Iso.refl_trans]

theorem cast_cast {f g h : A ⟶ B} [IsQuasiFinite f] [IsQuasiFinite g] [IsQuasiFinite h]
    (α : Comparison sh sh' f) (w : f = g) (w' : g = h) :
    (α.cast w).cast w' = α.cast (w.trans w') := by
  subst w
  subst w'
  rw [cast_rfl]

variable [IsNoetherianRing B]

theorem cast_comp {f f' : A ⟶ B} {g : B ⟶ C} [IsQuasiFinite f] [IsQuasiFinite f']
    [IsQuasiFinite g] (α : Comparison sh sh' f) (w : f = f') (β : Comparison sh sh' g) :
    (α.cast w).comp β = (α.comp β).cast (congrArg (· ≫ g) w) := by
  subst w
  rw [cast_rfl, cast_rfl]

theorem comp_cast {f : A ⟶ B} {g g' : B ⟶ C} [IsQuasiFinite f] [IsQuasiFinite g]
    [IsQuasiFinite g'] (α : Comparison sh sh' f) (β : Comparison sh sh' g) (w : g = g') :
    α.comp (β.cast w) = (α.comp β).cast (congrArg (f ≫ ·) w) := by
  subst w
  rw [cast_rfl, cast_rfl]

end

/-- Replacing the étale epimorphism `g` by `l`, with `g = k ≫ l` for a finite `k`, does not change
the comparison. -/
theorem ofFinite_comp_ofEtale [IsNoetherianRing C] [IsNoetherianRing E] {g : C ⟶ B} {k : C ⟶ E}
    {l : E ⟶ B} [IsQuasiFinite g] [IsQuasiFinite k] [IsQuasiFinite l] (w : k ≫ l = g)
    (hk : k.hom.Finite) (hg : g.hom.Etale) [Epi g] (hl : l.hom.Etale)
    (hl' : Function.Injective l.hom) :
    (ofFinite sh sh' k hk).comp (ofEtale sh sh' l hl) = (ofEtale sh sh' g hg).cast w.symm := by
  have := isNoetherianRing_of_isQuasiFinite g
  have : Epi (k ≫ l) := w ▸ inferInstance
  have : Epi l := epi_of_epi k l
  have h := comp_baseChange sh sh' (isPushout_of_epi (v := 𝟙 B) w (flat_of_etale hg) hl' (.id _))
    hk hl hg (.id _)
  rw [h]
  exact congrArg (cast · w.symm) (comp_ofFinite_id _ _)

theorem isQuasiFinite_of_finite {f : A ⟶ B} (h : f.hom.Finite) : IsQuasiFinite f :=
  ⟨.of_finite h, .of_finite h⟩

theorem isQuasiFinite_of_etale {f : A ⟶ B} (h : f.hom.Etale) : IsQuasiFinite f :=
  ⟨quasiFinite_of_etale h, finiteType_of_etale h⟩

variable [IsNoetherianRing A]

variable (sh sh') in
/-- The comparison given by a finite map followed by an étale map. -/
def ofFactor (g : A ⟶ C) (h : C ⟶ B) (hg : g.hom.Finite) (hh : h.hom.Etale) {f : A ⟶ B}
    [IsQuasiFinite f] (w : g ≫ h = f) : Comparison sh sh' f :=
  haveI := isNoetherianRing_of_finite hg
  haveI := isQuasiFinite_of_finite hg
  haveI := isQuasiFinite_of_etale hh
  ((ofFinite sh sh' g hg).comp (ofEtale sh sh' h hh)).cast w

theorem ofFactor_refine {g : A ⟶ C} {k : C ⟶ E} {l : E ⟶ B} (hg : g.hom.Finite)
    (hh : (k ≫ l).hom.Etale) [Epi (k ≫ l)] (hk : k.hom.Finite) (hl : l.hom.Etale)
    (hl' : Function.Injective l.hom) {f : A ⟶ B} [IsQuasiFinite f] (w : g ≫ k ≫ l = f) :
    ofFactor sh sh' g (k ≫ l) hg hh w = ofFactor sh sh' (g ≫ k) l (hk.comp hg) hl w := by
  have := isNoetherianRing_of_finite hg
  have := isNoetherianRing_of_finite hk
  have := isQuasiFinite_of_finite hg
  have := isQuasiFinite_of_finite hk
  have := isQuasiFinite_of_etale hl
  have h1 := ofFinite_comp_ofEtale (sh := sh) (sh' := sh') rfl hk hh hl hl'
  rw [cast_rfl] at h1
  subst w
  refine (cast_rfl _).trans (Eq.trans ?_ (cast_rfl _).symm)
  rw [← h1]
  refine (comp_assoc _ _ _).symm.trans ?_
  rw [ofFinite_comp]

theorem ofFactor_congr {g g' : A ⟶ C} {h : C ⟶ B} (hg : g.hom.Finite) (hh : h.hom.Etale)
    {f : A ⟶ B} [IsQuasiFinite f] (w : g ≫ h = f) (hg' : g'.hom.Finite) (w' : g' ≫ h = f)
    (e : g = g') : ofFactor sh sh' g h hg hh w = ofFactor sh sh' g' h hg' hh w' := by
  subst e
  rfl

/-- The comparison does not depend on the factorisation. -/
theorem ofFactor_eq {C' : CommRingCat.{u}} {g : A ⟶ C} {h : C ⟶ B} {g' : A ⟶ C'} {h' : C' ⟶ B}
    (hg : g.hom.Finite) (hh : h.hom.Etale) [Epi h] (hg' : g'.hom.Finite) (hh' : h'.hom.Etale)
    [Epi h'] {f : A ⟶ B} [IsQuasiFinite f] (w : g ≫ h = f) (w' : g' ≫ h' = f) :
    ofFactor sh sh' g h hg hh w = ofFactor sh sh' g' h' hg' hh' w' := by
  obtain ⟨E, k, k', l, rfl, rfl, hl', e, hfin⟩ := exists_refinement (w.trans w'.symm) hg hg'
  have hk : k.hom.Finite := .of_comp_finite hfin
  have hk' : k'.hom.Finite := .of_comp_finite (f := g'.hom) (by rw [e] at hfin; exact hfin)
  have : Epi l := epi_of_epi k l
  have hl : l.hom.Etale :=
    etale_of_isPushout (isPushout_of_epi (v := 𝟙 B) rfl (flat_of_etale hh) hl' (.id _)) hh
  rw [ofFactor_refine hg hh hk hl hl' w, ofFactor_refine hg' hh' hk' hl hl' w']
  exact ofFactor_congr _ _ _ _ _ e

theorem exists_ofFactor (f : A ⟶ B) [hf : IsQuasiFinite f] : ∃ α : Comparison sh sh' f,
    ∃ (C : CommRingCat.{u}) (g : A ⟶ C) (h : C ⟶ B) (hg : g.hom.Finite) (hh : h.hom.Etale)
      (w : g ≫ h = f), Epi h ∧ α = ofFactor sh sh' g h hg hh w := by
  obtain ⟨C, g, h, hg, hh, he, -, w⟩ := exists_finite_etale_epi f hf.quasiFinite hf.finiteType
  exact ⟨_, C, g, h, hg, hh, w, he, rfl⟩

variable (sh sh') in
/-- The canonical comparison of two systems of exceptional inverse images. -/
def canonical (f : A ⟶ B) [IsQuasiFinite f] : Comparison sh sh' f := (exists_ofFactor f).choose

theorem canonical_eq {g : A ⟶ C} {h : C ⟶ B} (hg : g.hom.Finite) (hh : h.hom.Etale) [Epi h]
    {f : A ⟶ B} [IsQuasiFinite f] (w : g ≫ h = f) :
    canonical sh sh' f = ofFactor sh sh' g h hg hh w := by
  obtain ⟨C', g', h', hg', hh', w', he, h⟩ :=
    (exists_ofFactor (sh := sh) (sh' := sh') f).choose_spec
  exact h.trans (ofFactor_eq hg' hh' hg hh w' w)

/-- The canonical comparisons are compatible with composition. -/
theorem canonical_comp [IsNoetherianRing B] (f : A ⟶ B) (f' : B ⟶ D) [hf : IsQuasiFinite f]
    [hf' : IsQuasiFinite f'] :
    canonical sh sh' (f ≫ f') = (canonical sh sh' f).comp (canonical sh sh' f') := by
  obtain ⟨C, g, h, hg, hh, he, -, rfl⟩ := exists_finite_etale_epi f hf.quasiFinite hf.finiteType
  obtain ⟨C', g', h', hg', hh', he', -, rfl⟩ :=
    exists_finite_etale_epi f' hf'.quasiFinite hf'.finiteType
  have := isNoetherianRing_of_finite hg
  have := isNoetherianRing_of_finite hg'
  have := isQuasiFinite_of_finite hg
  have := isQuasiFinite_of_finite hg'
  have := isQuasiFinite_of_etale hh
  have := isQuasiFinite_of_etale hh'
  have hq : IsQuasiFinite (h ≫ g') := inferInstance
  obtain ⟨E, k, l, hk, hl, hle, hl', w⟩ :=
    exists_finite_etale_epi (h ≫ g') hq.quasiFinite hq.finiteType
  have := isNoetherianRing_of_finite hk
  have := isQuasiFinite_of_finite hk
  have := isQuasiFinite_of_etale hl
  have h1 := comp_baseChange sh sh' (isPushout_of_epi w (flat_of_etale hh) hl' hg') hk hl hh hg'
  rw [canonical_eq hg hh rfl, canonical_eq hg' hh' rfl,
    canonical_eq (g := g ≫ k) (h := l ≫ h') (hk.comp hg)
      (RingHom.Etale.stableUnderComposition _ _ hl hh')
      (by simp only [Category.assoc, reassoc_of% w])]
  have h2 : (ofEtale sh sh' h hh).comp (ofFinite sh sh' g' hg') =
      ((ofFinite sh sh' k hk).comp (ofEtale sh sh' l hl)).cast w := by
    rw [h1, cast_cast, cast_rfl]
  have h3 : ofFactor sh sh' g h hg hh rfl = (ofFinite sh sh' g hg).comp (ofEtale sh sh' h hh) :=
    cast_rfl _
  have h4 : ofFactor sh sh' g' h' hg' hh' rfl =
      (ofFinite sh sh' g' hg').comp (ofEtale sh sh' h' hh') := cast_rfl _
  have h5 : ((ofFinite sh sh' g hg).comp (ofEtale sh sh' h hh)).comp
      ((ofFinite sh sh' g' hg').comp (ofEtale sh sh' h' hh')) =
      (ofFinite sh sh' g hg).comp (((ofEtale sh sh' h hh).comp (ofFinite sh sh' g' hg')).comp
        (ofEtale sh sh' h' hh')) :=
    (comp_assoc _ _ _).trans (congrArg (comp _) (comp_assoc _ _ _).symm)
  have h6 : (ofFinite sh sh' g hg).comp (((ofFinite sh sh' k hk).comp (ofEtale sh sh' l hl)).comp
      (ofEtale sh sh' h' hh')) = (ofFinite sh sh' (g ≫ k) (hk.comp hg)).comp
        (ofEtale sh sh' (l ≫ h') (RingHom.Etale.stableUnderComposition _ _ hl hh')) := by
    rw [← ofFinite_comp _ _ _ _ hg hk, ← ofEtale_comp _ _ _ _ hl hh']
    exact (congrArg (comp _) (comp_assoc _ _ _)).trans (comp_assoc _ _ _).symm
  rw [h3, h4, h5, h2, cast_comp, comp_cast]
  exact congrArg (cast · _) h6.symm

/-- On a surjective étale map the two canonical comparisons agree. -/
theorem ofFinite_eq_ofEtale (s : A ⟶ B) [IsQuasiFinite s] (h : Function.Surjective s.hom)
    (he : s.hom.Etale) : ofFinite sh sh' s (.of_surjective _ h) = ofEtale sh sh' s he := by
  have := isNoetherianRing_of_isQuasiFinite s
  have : Epi s := ConcreteCategory.epi_of_surjective s h
  have h1 := comp_baseChange sh sh' (isPushout_of_epi (k := s) (g := s) (l := 𝟙 B) (v := 𝟙 B) rfl
    (flat_of_etale he) Function.injective_id (.id _)) (.of_surjective _ h)
      (.of_bijective Function.bijective_id) he (.id _)
  rw [← comp_ofEtale_id (.of_bijective Function.bijective_id) (ofFinite sh sh' s _)]
  exact h1.trans ((cast_rfl _).trans (comp_ofFinite_id _ _))

/-- On finite maps the canonical comparison is the obvious one. -/
theorem canonical_finite (f : A ⟶ B) [IsQuasiFinite f] (hf : f.hom.Finite) :
    canonical sh sh' f = ofFinite sh sh' f hf := by
  have := isNoetherianRing_of_finite hf
  rw [canonical_eq (h := 𝟙 B) hf (.of_bijective Function.bijective_id) (Category.comp_id f)]
  exact (cast_rfl _).trans (comp_ofEtale_id _ _)

theorem ofFinite_congr {f g : A ⟶ B} [IsQuasiFinite f] [IsQuasiFinite g] (w : f = g)
    (hf : f.hom.Finite) (hg : g.hom.Finite) :
    ofFinite sh sh' f hf = (ofFinite sh sh' g hg).cast w.symm := by
  subst w
  exact (cast_rfl _).symm

/-- For an étale map `f`, its base change along a finite map `g` and a section `s` of the latter,
the comparison for the factorisation over `g` is the obvious one. -/
theorem ofFactor_of_section {f : A ⟶ B} [IsQuasiFinite f] {g : A ⟶ C} {i : C ⟶ D} {j : B ⟶ D}
    {s : D ⟶ B} (h : IsPushout g f i j) (w : j ≫ s = 𝟙 B) (hf : f.hom.Etale) (hg : g.hom.Finite)
    (hi : i.hom.Etale) (hj : j.hom.Finite) (hs : s.hom.Etale) (w' : g ≫ i ≫ s = f) :
    ofFactor sh sh' g (i ≫ s) hg (RingHom.Etale.stableUnderComposition _ _ hi hs) w' =
      ofEtale sh sh' f hf := by
  have := isNoetherianRing_of_finite hg
  have := isNoetherianRing_of_isQuasiFinite f
  have := isNoetherianRing_of_finite hj
  have := isQuasiFinite_of_finite hg
  have := isQuasiFinite_of_finite hj
  have := isQuasiFinite_of_etale hi
  have := isQuasiFinite_of_etale hs
  have hs' : Function.Surjective s.hom := fun b => ⟨j.hom b, congr($(w).hom b)⟩
  have h1 := comp_baseChange sh sh' h hg hi hf hj
  have h2 : (ofFinite sh sh' g hg).comp (ofEtale sh sh' (i ≫ s)
      (RingHom.Etale.stableUnderComposition _ _ hi hs)) =
      ((ofFinite sh sh' g hg).comp (ofEtale sh sh' i hi)).comp (ofEtale sh sh' s hs) := by
    rw [← ofEtale_comp _ _ _ _ hi hs]
    exact (comp_assoc _ _ _).symm
  have h3 : ((ofEtale sh sh' f hf).comp (ofFinite sh sh' j hj)).comp (ofEtale sh sh' s hs) =
      (ofEtale sh sh' f hf).comp
        (ofFinite sh sh' (j ≫ s) (RingHom.Finite.comp (.of_surjective _ hs') hj)) := by
    rw [← ofFinite_eq_ofEtale s hs' hs, ← ofFinite_comp _ _ _ _ hj (.of_surjective _ hs')]
    exact comp_assoc _ _ _
  have h4 : (ofEtale sh sh' f hf).comp (ofFinite sh sh' (j ≫ s)
      (RingHom.Finite.comp (.of_surjective _ hs') hj)) =
      (ofEtale sh sh' f hf).cast (congrArg (f ≫ ·) w.symm) := by
    rw [ofFinite_congr w _ (.id _), comp_cast]
    exact congrArg (cast · _) (comp_ofFinite_id _ _)
  rw [ofFactor, h2, h1, cast_comp, h3, h4, cast_cast, cast_cast]
  exact cast_rfl _

open Limits in
/-- On étale maps the canonical comparison is the obvious one. -/
theorem canonical_etale (f : A ⟶ B) [hf : IsQuasiFinite f] (he : f.hom.Etale) :
    canonical sh sh' f = ofEtale sh sh' f he := by
  obtain ⟨C, g, h, hg, hh, hhe, -, w⟩ := exists_finite_etale_epi f hf.quasiFinite hf.finiteType
  have hp := IsPushout.of_hasPushout g f
  have e : g ≫ h = f ≫ 𝟙 B := w.trans (Category.comp_id f).symm
  have hi : (pushout.inl g f).hom.Etale := etale_of_isPushout hp he
  have hj : (pushout.inr g f).hom.Finite := finite_of_isPushout hp.flip hg
  have w' : pushout.inl g f ≫ pushout.desc h (𝟙 B) e = h := pushout.inl_desc ..
  have hs : (pushout.desc h (𝟙 B) e).hom.Etale := etale_of_comp hi (by rwa [w'])
  have : Epi (pushout.inl g f ≫ pushout.desc h (𝟙 B) e) := by rwa [w']
  rw [← ofFactor_of_section hp (pushout.inr_desc _ _ e) he hg hi hj hs (by rw [w', w])]
  exact canonical_eq hg _ _

theorem symm_comp [IsNoetherianRing B] {f : A ⟶ B} {g : B ⟶ C} [IsQuasiFinite f]
    [IsQuasiFinite g] (α : Comparison sh sh' f) (β : Comparison sh sh' g) :
    comp (sh := sh') (sh' := sh) α.symm β.symm = (α.comp β).symm := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  refine (comp_hom_app (sh := sh') (sh' := sh) (f := f) (g := g) α.symm β.symm M).trans ?_
  have h : (α.comp β).symm.hom.app M = (((pullComp sh' f g).hom.app M ≫
      β.inv.app ((pull sh' f).obj M)) ≫ (pull sh g).map (α.inv.app M)) ≫
        (pullComp sh f g).inv.app M := rfl
  rw [h, Category.assoc, Category.assoc, ← β.inv.naturality_assoc]
  rfl

end Comparison

/-- **Exceptional inverse images are unique**: between two systems there is exactly one family of
isomorphisms compatible with composition and with the descriptions on finite and étale maps. -/
theorem existsUnique_comparison (sh sh' : CommRingCat.UpperShriek.{u}) :
    ∃! α : ∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f),
        Comparison sh sh' f,
      (∀ (A B C : CommRingCat.{u}) (_ : IsNoetherianRing A) (_ : IsNoetherianRing B) (f : A ⟶ B)
        (g : B ⟶ C) (_ : IsQuasiFinite f) (_ : IsQuasiFinite g),
          α A C _ (f ≫ g) _ = (α A B _ f _).comp (α B C _ g _)) ∧
      (∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f)
        (hf : f.hom.Finite), α A B _ f _ = .ofFinite sh sh' f hf) ∧
      (∀ (A B : CommRingCat.{u}) (_ : IsNoetherianRing A) (f : A ⟶ B) (_ : IsQuasiFinite f)
        (hf : f.hom.Etale), α A B _ f _ = .ofEtale sh sh' f hf) := by
  refine ⟨fun A B _ f _ => .canonical sh sh' f,
    ⟨fun A B C _ _ f g _ _ => Comparison.canonical_comp f g,
      fun A B _ f _ hf => Comparison.canonical_finite f hf,
      fun A B _ f _ hf => Comparison.canonical_etale f hf⟩, ?_⟩
  rintro α ⟨h1, h2, h3⟩
  ext A B _ f hf : 5
  obtain ⟨C, g, h, hg, hh, he, -, rfl⟩ := exists_finite_etale_epi f hf.quasiFinite hf.finiteType
  have := isNoetherianRing_of_finite hg
  have := Comparison.isQuasiFinite_of_finite hg
  have := Comparison.isQuasiFinite_of_etale hh
  rw [Comparison.canonical_eq hg hh rfl, h1 _ _ _ _ _ g h, h2 _ _ _ g _ hg, h3 _ _ _ h _ hh]
  exact (Comparison.cast_rfl _).symm

end ComplementaryLemmas.UpperShriek
