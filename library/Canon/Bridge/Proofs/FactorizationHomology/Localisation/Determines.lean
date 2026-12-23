/-
Transformations of functors out of the vertex of a cocone and maps of the composed cocones.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Extension.Extend
import Canon.Bridge.Proofs.FactorizationHomology.Families.Subfamily
import Canon.Bridge.Proofs.FactorizationHomology.Localisation.Refinement

/-!
# Functors determined on a cocone

* `DiskFunctor.PathCocone.Determines c Φ Φ'`: every map between the composites of `c` with two
  functors comes from exactly one transformation of the functors.
* `Determines.congr`, `Determines.postcomp`, `Determines.of_refinement`: it passes along
  isomorphic cocones, full functors that are surjective on objects and refinements.
* `Determines.comp`, `Determines.congr_functor`, `Determines.pi`, `Determines.of_subsingleton`:
  composites, isomorphic functors, products and targets with one morphism between any two objects.
* `Determines.existsUnique_iso`: isomorphisms of composites come from exactly one isomorphism.
-/

open CategoryTheory

noncomputable section

namespace FactorizationHomology.Bridge.DiskFunctor.PathCocone

universe vE uE vE' uE' vE'' uE'' v u

variable {C : Type*} [Category C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {hC : ContinuousComp C}
  {P : C → Prop} {F : DiskFunctor.{v, u} hC P} {M M' : C} {A : Type uE} [Category.{vE} A]
  {B : Type uE'} [Category.{vE'} B] {A' : Type uE''} [Category.{vE''} A']

/-- Every map between the composites of a cocone with two functors comes from exactly one
transformation. -/
def Determines (c : F.PathCocone M A) (Φ Φ' : A ⥤ B) : Prop :=
  ∀ u : (c.postcomp Φ).cocone ⟶ (c.postcomp Φ').cocone,
    ∃! θ : Φ ⟶ Φ', ∀ D f x, θ.app ((c.cocone.leg D f).obj x) = (u.app D f).app x

variable {c c' : F.PathCocone M A} {Φ Φ' : A ⥤ B}

/-- It passes along isomorphic cocones. -/
theorem Determines.congr (h : Determines c' Φ Φ') (i : c ≅ c') : Determines c Φ Φ' := fun u => by
  obtain ⟨θ, hθ, hu⟩ := h ((postcompMapIso i Φ).inv.hom ≫ u ≫ (postcompMapIso i Φ').hom.hom)
  refine ⟨θ, fun D f x => ?_, fun θ' hθ' => hu θ' fun D f x => ?_⟩
  · exact to_source (Φ.mapIso ((appIso i D f).app x)) (Φ'.mapIso ((appIso i D f).app x))
      (θ.naturality ((appIso i D f).hom.app x)) (hθ D f x)
  · exact to_target (Φ.mapIso ((appIso i D f).app x)) (Φ'.mapIso ((appIso i D f).app x))
      (θ'.naturality ((appIso i D f).hom.app x)) (hθ' D f x)
where
  to_source {a a' b b' : B} {t : a ⟶ a'} {t' : b ⟶ b'} {e : a ⟶ a'} (v : a ≅ b) (v' : a' ≅ b')
      (hn : v.hom ≫ t' = t ≫ v'.hom) (h : t' = v.inv ≫ e ≫ v'.hom) : t = e := by
    subst h
    simpa using hn.symm
  to_target {a a' b b' : B} {t : a ⟶ a'} {t' : b ⟶ b'} {e : a ⟶ a'} (v : a ≅ b) (v' : a' ≅ b')
      (hn : v.hom ≫ t' = t ≫ v'.hom) (h : t = e) : t' = v.inv ≫ e ≫ v'.hom := by
    subst h
    rw [← cancel_epi v.hom, hn, Iso.hom_inv_id_assoc]

/-- It passes along full functors that are surjective on objects. -/
theorem Determines.postcomp {Q : A ⥤ A'} [Q.Full] (hQ : Function.Surjective Q.obj)
    {Ψ Ψ' : A' ⥤ B} (h : Determines c (Q ⋙ Ψ) (Q ⋙ Ψ')) : Determines (c.postcomp Q) Ψ Ψ' :=
  fun u => by
  obtain ⟨θ, hθ, hu⟩ := h ((postcompComp c Q Ψ).inv.hom ≫ u ≫ (postcompComp c Q Ψ').hom.hom)
  obtain ⟨η, hη⟩ := (bijective_whiskerLeft_of_full Q hQ Ψ Ψ').2 θ
  refine ⟨η, fun D f x => ((NatTrans.congr_app hη _).trans (hθ D f x)).trans
    ((Category.id_comp _).trans (Category.comp_id _)),
    fun η' hη' => (bijective_whiskerLeft_of_full Q hQ Ψ Ψ').1 ((hu _ fun D f x => ?_).trans hη.symm)⟩
  exact (hη' D f x).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It passes back along full functors that are surjective on objects. -/
theorem Determines.comp {Q : A ⥤ A'} [Q.Full] (hQ : Function.Surjective Q.obj) {Ψ Ψ' : A' ⥤ B}
    (h : Determines (c.postcomp Q) Ψ Ψ') : Determines c (Q ⋙ Ψ) (Q ⋙ Ψ') := fun u => by
  obtain ⟨η, hη, hu⟩ := h ((postcompComp c Q Ψ).hom.hom ≫ u ≫ (postcompComp c Q Ψ').inv.hom)
  refine ⟨Functor.whiskerLeft Q η, fun D f x => (hη D f x).trans
    ((Category.id_comp _).trans (Category.comp_id _)), fun θ hθ => ?_⟩
  obtain ⟨η', hη'⟩ := (bijective_whiskerLeft_of_full Q hQ Ψ Ψ').2 θ
  refine hη'.symm.trans (congrArg (Functor.whiskerLeft Q) (hu η' fun D f x => ?_))
  exact ((NatTrans.congr_app hη' _).trans (hθ D f x)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- It passes along isomorphic functors. -/
theorem Determines.congr_functor {Φ₁ Φ₁' : A ⥤ B} (h : Determines c Φ Φ') (i : Φ ≅ Φ₁)
    (i' : Φ' ≅ Φ₁') : Determines c Φ₁ Φ₁' := fun u => by
  obtain ⟨θ, hθ, hu⟩ := h ((whiskerIso c i).hom.hom ≫ u ≫ (whiskerIso c i').inv.hom)
  refine ⟨i.inv ≫ θ ≫ i'.hom, fun D f x => ?_, fun θ' hθ' => ?_⟩
  · change i.inv.app _ ≫ θ.app _ ≫ i'.hom.app _ = _
    rw [hθ D f x]
    exact cancel_conj (i.app _) (i'.app _) _
  · rw [← hu (i.hom ≫ θ' ≫ i'.inv) fun D f x => ?_]
    · simp
    · exact congrArg (fun t => i.hom.app _ ≫ t ≫ i'.inv.app _) (hθ' D f x)
where
  cancel_conj {a a' b b' : B} (v : a ≅ b) (v' : a' ≅ b') (t : b ⟶ b') :
      v.inv ≫ (v.hom ≫ t ≫ v'.inv) ≫ v'.hom = t := by
    simp

/-- Into a product it is checked on the coordinates. -/
theorem Determines.pi {I : Type} {T : I → Type uE'} [∀ i, Category.{vE'} (T i)]
    {Φ Φ' : A ⥤ ∀ i, T i} (h : ∀ i, Determines c (Φ ⋙ Pi.eval T i) (Φ' ⋙ Pi.eval T i)) :
    Determines c Φ Φ' := fun u => by
  choose θ hθ hu using fun i => h i
    ({ app := fun D f => Functor.whiskerRight (u.app D f) (Pi.eval T i)
       comm := fun a f' f w => NatTrans.ext <| funext fun x =>
        congrFun (NatTrans.congr_app (u.comm a f' f w) x) i } :
      SliceCocone.Hom (c.postcomp (Φ ⋙ Pi.eval T i)).cocone
        (c.postcomp (Φ' ⋙ Pi.eval T i)).cocone)
  exact ⟨{ app := fun x i => (θ i).app x
           naturality := fun _ _ v => funext fun i => (θ i).naturality v },
    fun D f x => funext fun i => hθ i D f x,
    fun η hη => NatTrans.ext (funext fun x => funext fun i => congrArg (fun t => NatTrans.app t x)
      (hu i (Functor.whiskerRight η (Pi.eval T i)) fun D f x => congrFun (hη D f x) i))⟩

/-- It holds into categories with one object and one morphism. -/
theorem Determines.of_subsingleton [Subsingleton B] (hB : ∀ x y : B, Subsingleton (x ⟶ y))
    (c : F.PathCocone M A) (Φ Φ' : A ⥤ B) : Determines c Φ Φ' := fun _ =>
  ⟨{ app := fun _ => eqToHom (Subsingleton.elim _ _)
     naturality := fun _ _ _ => (hB _ _).elim _ _ }, fun _ _ _ => (hB _ _).elim _ _,
    fun _ _ => NatTrans.ext (funext fun _ => (hB _ _).elim _ _)⟩

/-- It passes from the cocone composed with a mono, given a refinement along it. -/
theorem Determines.of_refinement {g : M' ⟶ M} [Mono g] (h : Determines (c.precomp g) Φ Φ')
    (R : SliceCocone.Refinement (c.postcomp Φ).cocone (c.postcomp Φ').cocone g) :
    Determines c Φ Φ' := fun u => by
  let u' : ((c.precomp g).postcomp Φ).cocone ⟶ ((c.precomp g).postcomp Φ').cocone :=
    ({ app := fun D e => u.app D (e ≫ g)
       comm := fun a e' e w => u.comm a (e' ≫ g) (e ≫ g) _ } :
      SliceCocone.Hom ((c.precomp g).postcomp Φ).cocone ((c.precomp g).postcomp Φ').cocone)
  obtain ⟨θ, hθ, hu⟩ := h u'
  refine ⟨θ, fun D f x => ?_, fun θ' hθ' => hu θ' fun D e x => hθ' D (e ≫ g) x⟩
  let w : (c.postcomp Φ).cocone ⟶ (c.postcomp Φ').cocone :=
    ({ app := fun D f => Functor.whiskerLeft (c.cocone.leg D f) θ
       comm := fun a f' f w => NatTrans.ext <| funext fun x => (congrArg (_ ≫ ·)
        (Category.comp_id _)).trans ((θ.naturality _).symm.trans
          (congrArg (· ≫ _) (Category.comp_id _).symm)) } :
      SliceCocone.Hom (c.postcomp Φ).cocone (c.postcomp Φ').cocone)
  obtain ⟨m, -, huniq⟩ := R.existsUnique_extend
    (({ app := fun D e => u.app D (e ≫ g), comm := fun a e' e w => u.comm a (e' ≫ g) (e ≫ g) _ } :
      SliceCocone.Hom (precompCocone (c.postcomp Φ).cocone g)
        (precompCocone (c.postcomp Φ').cocone g)))
  have hw : w = u := (huniq w fun D e => NatTrans.ext (funext fun x => hθ D e x)).trans
    (huniq u fun _ _ => rfl).symm
  exact congrArg (fun v : (c.postcomp Φ).cocone ⟶ (c.postcomp Φ').cocone => (v.app D f).app x) hw

/-- Isomorphisms of the composites come from exactly one isomorphism. -/
theorem Determines.existsUnique_iso (h : Determines c Φ Φ') (h' : Determines c Φ' Φ)
    (h₁ : Determines c Φ Φ) (h₂ : Determines c Φ' Φ') (e : c.postcomp Φ ≅ c.postcomp Φ') :
    ∃! θ : Φ ≅ Φ', ∀ D f x, θ.hom.app ((c.cocone.leg D f).obj x) = (e.hom.hom.app D f).app x := by
  obtain ⟨θ, hθ, hu⟩ := h e.hom.hom
  obtain ⟨θ', hθ', -⟩ := h' e.inv.hom
  have e₁ : θ ≫ θ' = 𝟙 Φ := by
    obtain ⟨_, -, hq⟩ := h₁ (e.hom ≫ e.inv).hom
    exact (hq _ fun D f x => by rw [NatTrans.comp_app, hθ, hθ']; rfl).trans
      (hq _ fun D f x => by rw [e.hom_inv_id]; rfl).symm
  have e₂ : θ' ≫ θ = 𝟙 Φ' := by
    obtain ⟨_, -, hq⟩ := h₂ (e.inv ≫ e.hom).hom
    exact (hq _ fun D f x => by rw [NatTrans.comp_app, hθ, hθ']; rfl).trans
      (hq _ fun D f x => by rw [e.inv_hom_id]; rfl).symm
  exact ⟨⟨θ, θ', e₁, e₂⟩, hθ, fun η hη => Iso.ext (hu η.hom hη)⟩

end FactorizationHomology.Bridge.DiskFunctor.PathCocone

end
