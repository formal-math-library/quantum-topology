/-
Stacks in groupoids from descent of morphisms and of objects.
-/
import Canon.ClassicalLanglands.AlgebraicStack

/-!
# A criterion for stacks in groupoids

A category fibred in groupoids is a stack as soon as morphisms glue uniquely along covering sieves
and compatible objects over the members of a covering sieve come from an object over the base.

## Main results

* `CategoryTheory.Functor.isStackInGroupoids_of_descent`.
-/

noncomputable section

universe w v w' v'

open CategoryTheory

namespace CategoryTheory.Functor

variable {𝒮 : Type w'} [Category.{v'} 𝒮] {𝒳 : Type w} [Category.{v} 𝒳] {p : 𝒳 ⥤ 𝒮}

/-- Morphisms glue uniquely along covering sieves. -/
def GluesHom (p : 𝒳 ⥤ 𝒮) (J : GrothendieckTopology 𝒮) : Prop :=
  ∀ ⦃a b : 𝒳⦄ (g : p.obj a ⟶ p.obj b) (R : Sieve (p.obj a)), R ∈ J (p.obj a) →
    ∀ (m : ∀ (c : 𝒳) (φ : c ⟶ a), R (p.map φ) → (c ⟶ b)),
      (∀ c φ h, p.map (m c φ h) = p.map φ ≫ g) →
      (∀ (c c' : 𝒳) (ψ : c' ⟶ c) φ h, ψ ≫ m c φ h =
        m c' (ψ ≫ φ) (by rw [p.map_comp]; exact R.downward_closed h _)) →
      ∃! n : a ⟶ b, p.map n = g ∧ ∀ c φ h, φ ≫ n = m c φ h

/-- Objects descend along covering sieves: objects over the members of the sieve with compatible
cartesian maps between them are the restrictions of an object over the base, that is, they have
compatible cartesian maps to it.  In a category fibred in groupoids every map is cartesian. -/
def GluesObj (p : 𝒳 ⥤ 𝒮) (J : GrothendieckTopology 𝒮) : Prop :=
  ∀ ⦃S : 𝒮⦄ (R : Sieve S), R ∈ J S → ∀ (D : R.arrows.category ⥤ 𝒳)
    (hD : D ⋙ p = R.arrows.diagram),
    (∀ ⦃i j : R.arrows.category⦄ (u : i ⟶ j),
      p.IsStronglyCartesian (p.map (D.map u)) (D.map u)) →
      ∃ (b : 𝒳) (hb : p.obj b = S) (φ : ∀ j, D.obj j ⟶ b),
        (∀ j, p.map (φ j) = eqToHom (congr_obj hD j) ≫ j.obj.hom ≫ eqToHom hb.symm) ∧
        (∀ j, p.IsStronglyCartesian (p.map (φ j)) (φ j)) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j), D.map u ≫ φ j = φ i

/-- The projection of the value at an object over `S` of a functor over the base. -/
theorem obj_over {S : 𝒮} {F : Over S ⥤ 𝒳} (hF : F ⋙ p = Over.forget S) (f : Over S) :
    p.obj (F.obj f) = f.left :=
  congr_obj hF f

/-- The projection of the value at a map over `S` of a functor over the base. -/
theorem map_over {S : 𝒮} {F : Over S ⥤ 𝒳} (hF : F ⋙ p = Over.forget S) {f g : Over S}
    (u : f ⟶ g) :
    p.map (F.map u) = eqToHom (obj_over hF f) ≫ u.left ≫ eqToHom (obj_over hF g).symm :=
  congr_hom hF u

/-- A map over an identity projects to an equality. -/
theorem map_eq_eqToHom_of_isHomLift {a b : 𝒳} {x : 𝒮} {φ : a ⟶ b} (h : p.IsHomLift (𝟙 x) φ)
    {e : p.obj a = p.obj b} : p.map φ = eqToHom e := by
  rw [IsHomLift.fac' p (𝟙 x) φ]
  simp

/-- A map projecting to an equality is a map over an identity. -/
theorem isHomLift_of_map_eq_eqToHom {a b : 𝒳} {x : 𝒮} {φ : a ⟶ b} (ha : p.obj a = x)
    (hb : p.obj b = x) (h : p.map φ = eqToHom (ha.trans hb.symm)) : p.IsHomLift (𝟙 x) φ :=
  IsHomLift.of_fac' p _ _ ha hb (by simpa using h)

variable [p.IsFiberedInGroupoids]

/-- Lifts over one map with one composite to the base agree. -/
theorem hom_ext_of_fibered {a b c : 𝒳} (φ : b ⟶ c) {χ χ' : a ⟶ b} (h : p.map χ = p.map χ')
    (h' : χ ≫ φ = χ' ≫ φ) : χ = χ' := by
  have : p.IsHomLift (p.map χ) χ' := by rw [h]; exact .map χ'
  exact IsStronglyCartesian.ext p (p.map φ) φ (p.map χ) h'

/-- A map to the target of `φ` over a map through that of `φ` factors through `φ`. -/
theorem exists_lift_of_fibered {a b c : 𝒳} (φ : b ⟶ c) (ψ : a ⟶ c) (g : p.obj a ⟶ p.obj b)
    (h : g ≫ p.map φ = p.map ψ) : ∃ χ : a ⟶ b, p.map χ = g ∧ χ ≫ φ = ψ := by
  have : p.IsHomLift (g ≫ p.map φ) ψ := by rw [h]; exact .map ψ
  obtain ⟨χ, ⟨hχ, hc⟩, -⟩ :=
    IsStronglyCartesian.universal_property p (p.map φ) φ g (g ≫ p.map φ) rfl ψ
  exact ⟨χ, (IsHomLift.eq_of_isHomLift p g χ).symm, hc⟩

/-- A map over an isomorphism is an isomorphism. -/
theorem isIso_of_isIso_map {a b : 𝒳} (φ : a ⟶ b) [IsIso (p.map φ)] : IsIso φ :=
  IsStronglyCartesian.isIso_of_base_isIso p (p.map φ) φ

section Restriction

variable {J : GrothendieckTopology 𝒮} {S : 𝒮} {R : Sieve S} {F G : Over S ⥤ 𝒳}
  (hF : F ⋙ p = Over.forget S)

include hF in
set_option backward.isDefEq.respectTransparency.types false in
/-- A map into `F f` over a member of the sieve factors through the image of that member. -/
theorem exists_factor_of_fibered {f : Over S} {c : 𝒳} (φ : c ⟶ F.obj f) :
    ∃ χ : c ⟶ F.obj (Over.mk (p.map φ ≫ eqToHom (obj_over hF f) ≫ f.hom)),
      p.map χ = eqToHom (obj_over hF
        (Over.mk (p.map φ ≫ eqToHom (obj_over hF f) ≫ f.hom))).symm ∧
      χ ≫ F.map (Over.homMk (p.map φ ≫ eqToHom (obj_over hF f)) (Category.assoc _ _ _)) = φ :=
  exists_lift_of_fibered _ φ _ (by
    rw [map_over hF]
    simp)

variable (hG : G ⋙ p = Over.forget S)

include hF in
set_option backward.isDefEq.respectTransparency.types false in
/-- Transformations that agree on a covering sieve agree. -/
theorem natTrans_ext_of_covering (hm : p.GluesHom J) (hR : R ∈ J S) {α β : F ⟶ G}
    (hαβ : ∀ f, p.map (α.app f) = p.map (β.app f))
    (h : ∀ j : R.arrows.category, α.app j.obj = β.app j.obj) : α = β := by
  refine NatTrans.ext (funext fun f ↦ ?_)
  let k : p.obj (F.obj f) ⟶ S := eqToHom (obj_over hF f) ≫ f.hom
  obtain ⟨n, -, hn⟩ := hm (p.map (α.app f)) (R.pullback k) (J.pullback_stable k hR)
    (fun c φ _ ↦ φ ≫ α.app f) (fun c φ _ ↦ p.map_comp _ _)
    fun c c' ψ φ _ ↦ (Category.assoc _ _ _).symm
  refine (hn (α.app f) ⟨rfl, fun c φ _ ↦ rfl⟩).trans
    (hn (β.app f) ⟨(hαβ f).symm, fun c φ hφ ↦ ?_⟩).symm
  obtain ⟨χ, -, hχ⟩ := exists_factor_of_fibered hF φ
  rw [← hχ, Category.assoc, Category.assoc, α.naturality, β.naturality,
    show α.app _ = β.app _ from h (R.arrows.categoryMk _ hφ)]

include hF hG in
set_option backward.isDefEq.respectTransparency.types false in
/-- A transformation on a covering sieve extends. -/
theorem exists_natTrans_of_covering (hm : p.GluesHom J) (hR : R ∈ J S)
    (β : ObjectProperty.ι (fun f : Over S ↦ R f.hom) ⋙ F ⟶ ObjectProperty.ι _ ⋙ G)
    (hβ : ∀ j, p.map (β.app j) =
      eqToHom ((obj_over hF j.obj).trans (obj_over hG j.obj).symm)) :
    ∃ α : F ⟶ G,
      (∀ f, p.map (α.app f) = eqToHom ((obj_over hF f).trans (obj_over hG f).symm)) ∧
      ∀ j : R.arrows.category, α.app j.obj = β.app j := by
  have key : ∀ f : Over S, ∃ n : F.obj f ⟶ G.obj f,
      p.map n = eqToHom ((obj_over hF f).trans (obj_over hG f).symm) ∧
        ∀ (j : R.arrows.category) (u : j.obj ⟶ f),
          F.map u ≫ n = β.app j ≫ G.map u := by
    intro f
    let k : p.obj (F.obj f) ⟶ S := eqToHom (obj_over hF f) ≫ f.hom
    let jj : ∀ (c : 𝒳) (φ : c ⟶ F.obj f), R (p.map φ ≫ k) → R.arrows.category :=
      fun c φ hφ ↦ R.arrows.categoryMk (p.map φ ≫ k) hφ
    let uu : ∀ (c : 𝒳) (φ : c ⟶ F.obj f) (hφ : R (p.map φ ≫ k)), (jj c φ hφ).obj ⟶ f :=
      fun c φ hφ ↦ Over.homMk (p.map φ ≫ eqToHom (obj_over hF f)) (Category.assoc _ _ _)
    have hχ : ∀ (c : 𝒳) (φ : c ⟶ F.obj f) (hφ : R (p.map φ ≫ k)),
        ∃ χ : c ⟶ F.obj (jj c φ hφ).obj,
          p.map χ = eqToHom (obj_over hF (jj c φ hφ).obj).symm ∧ χ ≫ F.map (uu c φ hφ) = φ :=
      fun c φ hφ ↦ exists_factor_of_fibered hF φ
    choose χ hχ₁ hχ₂ using hχ
    obtain ⟨n, ⟨hn₁, hn₂⟩, -⟩ := hm (eqToHom ((obj_over hF f).trans (obj_over hG f).symm))
      (R.pullback k) (J.pullback_stable k hR)
      (fun c φ hφ ↦ χ c φ hφ ≫ β.app (jj c φ hφ) ≫ G.map (uu c φ hφ))
      (fun c φ hφ ↦ by
        rw [p.map_comp, p.map_comp, hχ₁, hβ,
          map_over hG]
        simp [uu])
      (fun c c' ψ φ hφ ↦ by
        have hφ' : R (p.map (ψ ≫ φ) ≫ k) := by
          rw [p.map_comp, Category.assoc]; exact R.downward_closed hφ _
        let v : jj c' (ψ ≫ φ) hφ' ⟶ jj c φ hφ := ObjectProperty.homMk (Over.homMk (p.map ψ) (by
          change p.map ψ ≫ p.map φ ≫ k = p.map (ψ ≫ φ) ≫ k
          rw [p.map_comp, Category.assoc]))
        have hv : v.hom ≫ uu c φ hφ = uu c' (ψ ≫ φ) hφ' := Over.OverMorphism.ext (by
          change p.map ψ ≫ p.map φ ≫ _ = p.map (ψ ≫ φ) ≫ _
          rw [p.map_comp, Category.assoc])
        have e : χ c' (ψ ≫ φ) hφ' ≫ F.map v.hom = ψ ≫ χ c φ hφ := by
          refine hom_ext_of_fibered (p := p) (F.map (uu c φ hφ)) ?_ ?_
          · rw [p.map_comp, p.map_comp, hχ₁, hχ₁,
              map_over hF]
            simp [v]
          · rw [Category.assoc, Category.assoc, hχ₂, ← F.map_comp, hv, hχ₂]
        have hnat : F.map v.hom ≫ β.app (jj c φ hφ) =
            β.app (jj c' (ψ ≫ φ) hφ') ≫ G.map v.hom := β.naturality v
        rw [← Category.assoc, ← e, Category.assoc, reassoc_of% hnat, ← G.map_comp, hv])
    refine ⟨n, hn₁, fun j u ↦ ?_⟩
    have hu : p.map (F.map u) ≫ k = eqToHom (obj_over hF j.obj) ≫ j.obj.hom := by
      rw [map_over hF]
      simp [k]
    have hφ : R (p.map (F.map u) ≫ k) := by
      rw [hu]
      exact R.downward_closed j.property _
    rw [hn₂ _ (F.map u) hφ]
    let v : jj _ (F.map u) hφ ⟶ j :=
      ObjectProperty.homMk (Over.homMk (eqToHom (obj_over hF j.obj)) hu.symm)
    have hv : v.hom ≫ u = uu _ (F.map u) hφ := Over.OverMorphism.ext (by
      change eqToHom (obj_over hF j.obj) ≫ u.left = p.map (F.map u) ≫ eqToHom (obj_over hF f)
      rw [map_over hF]
      simp)
    have e : χ _ (F.map u) hφ ≫ F.map v.hom = 𝟙 (F.obj j.obj) := by
      refine hom_ext_of_fibered (p := p) (F.map u) ?_ ?_
      · rw [p.map_comp, p.map_id, hχ₁, map_over hF]
        simp [v]
      · rw [Category.assoc, ← F.map_comp, hv, hχ₂, Category.id_comp]
    have hnat : F.map v.hom ≫ β.app j = β.app (jj _ (F.map u) hφ) ≫ G.map v.hom :=
      β.naturality v
    rw [← hv, G.map_comp, ← reassoc_of% hnat, reassoc_of% e]
  choose n hn hn' using key
  refine ⟨⟨fun f ↦ n f, fun f f' w ↦ ?_⟩, hn, fun j ↦ ?_⟩
  · obtain ⟨n₀, -, h₀⟩ := hm (p.map (F.map w ≫ n f'))
      (R.pullback (eqToHom (obj_over hF f) ≫ f.hom)) (J.pullback_stable _ hR)
      (fun c φ _ ↦ φ ≫ F.map w ≫ n f') (fun c φ _ ↦ p.map_comp _ _)
      fun c c' ψ φ _ ↦ (Category.assoc _ _ _).symm
    refine (h₀ (F.map w ≫ n f') ⟨rfl, fun c φ _ ↦ rfl⟩).trans (h₀ (n f ≫ G.map w) ⟨?_, ?_⟩).symm
    · rw [p.map_comp, p.map_comp, hn, hn,
        map_over hF,
        map_over hG]
      simp
    · intro c φ hφ
      obtain ⟨χ, -, hχ⟩ := exists_factor_of_fibered hF φ
      let j : R.arrows.category :=
        R.arrows.categoryMk (p.map φ ≫ eqToHom (obj_over hF f) ≫ f.hom) hφ
      let u : j.obj ⟶ f :=
        Over.homMk (p.map φ ≫ eqToHom (obj_over hF f)) (Category.assoc _ _ _)
      rw [← hχ, Category.assoc, Category.assoc, reassoc_of% hn' f j u, ← G.map_comp,
        ← hn' f' j (u ≫ w), F.map_comp, Category.assoc]
  · simpa using hn' j.obj j (𝟙 _)

end Restriction

set_option backward.isDefEq.respectTransparency.types false in
/-- **A category fibred in groupoids in which morphisms and objects glue is a stack.** -/
theorem isStackInGroupoids_of_descent {J : GrothendieckTopology 𝒮} (hm : p.GluesHom J)
    (ho : p.GluesObj J) : p.IsStackInGroupoids J where
  isEquivalence_restriction {S} R hR :=
    have happ : ∀ {F G : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
        (BasedCategory.ofFunctor p)} (α : F ⟶ G) (f : Over S),
        p.map (α.toNatTrans.app f) =
          eqToHom ((obj_over (F := F.toFunctor) F.w f).trans (obj_over (F := G.toFunctor) G.w f).symm) :=
      fun {F G} α f ↦ by
      exact map_eq_eqToHom_of_isHomLift (p := p)
        (α.isHomLift (rfl : (BasedCategory.ofFunctor (Over.forget S)).p.obj f = _))
    { faithful := ⟨fun {F G α β} h ↦ BasedNatTrans.homCategory.ext _ _
        (natTrans_ext_of_covering (p := p) (F := F.toFunctor) (G := G.toFunctor) F.w hm hR
          (fun f ↦ (happ α f).trans (happ β f).symm)
          fun j ↦ congrArg (fun γ ↦ γ.toNatTrans.app j) h)⟩
      full := ⟨fun {F G} β ↦ by
        obtain ⟨α, hα, hαβ⟩ := exists_natTrans_of_covering (p := p) (F := F.toFunctor)
          (G := G.toFunctor) F.w G.w hm hR β.toNatTrans fun j ↦ by
            exact map_eq_eqToHom_of_isHomLift (p := p)
              (β.isHomLift (rfl : (sieveBasedCategory R).p.obj j = _))
        exact ⟨⟨α, fun f ↦ isHomLift_of_map_eq_eqToHom (p := p) (obj_over (F := F.toFunctor) F.w f)
          (obj_over (F := G.toFunctor) G.w f) (hα f)⟩,
          BasedNatTrans.homCategory.ext _ _ (NatTrans.ext (funext hαβ))⟩⟩
      essSurj := ⟨fun D ↦ by
        obtain ⟨b, hb, φ, hφ, -, hnat⟩ := ho R hR D.toFunctor D.w fun _ _ _ ↦
          IsFiberedInGroupoids.isStronglyCartesian (p := p) _
        have hl : ∀ f : Over S, ∃ (c : 𝒳) (ψ : c ⟶ b),
            p.IsHomLift (f.hom ≫ eqToHom hb.symm) ψ :=
          fun f ↦ IsFiberedInGroupoids.exists_lift (p := p) (f.hom ≫ eqToHom hb.symm)
        choose c ψ hψ using hl
        have hc : ∀ f, p.obj (c f) = f.left := fun f ↦
          IsHomLift.domain_eq p (f.hom ≫ eqToHom hb.symm) (ψ f)
        have hψ' : ∀ f, p.map (ψ f) = eqToHom (hc f) ≫ f.hom ≫ eqToHom hb.symm := fun f ↦ by
          simpa using IsHomLift.fac' p (f.hom ≫ eqToHom hb.symm) (ψ f)
        have hmap : ∀ (f g : Over S) (u : f ⟶ g), ∃ χ : c f ⟶ c g,
            p.map χ = eqToHom (hc f) ≫ u.left ≫ eqToHom (hc g).symm ∧ χ ≫ ψ g = ψ f :=
          fun f g u ↦ exists_lift_of_fibered _ _ _ (by simp [hψ'])
        choose χ hχ₁ hχ₂ using hmap
        let E : Over S ⥤ 𝒳 :=
          { obj := c
            map := fun {f g} u ↦ χ f g u
            map_id := fun f ↦ hom_ext_of_fibered (p := p) (ψ f) (by simp [hχ₁]) (by simp [hχ₂])
            map_comp := fun u u' ↦ hom_ext_of_fibered (p := p) (ψ _) (by simp [hχ₁])
              (by simp [hχ₂]) }
        let E' : BasedFunctor (BasedCategory.ofFunctor (Over.forget S))
            (BasedCategory.ofFunctor p) :=
          { toFunctor := E
            w := Functor.ext hc fun f g u ↦ hχ₁ f g u }
        let D₀ : R.arrows.category ⥤ 𝒳 := D.toFunctor
        have hD : D₀ ⋙ p = R.arrows.diagram := D.w
        have hθ : ∀ j : R.arrows.category, ∃ θ : c j.obj ⟶ D₀.obj j,
            p.map θ = eqToHom ((hc j.obj).trans (congr_obj hD j).symm) ∧ θ ≫ φ j = ψ j.obj :=
          fun j ↦ exists_lift_of_fibered _ _ _ (by rw [hφ, hψ']; simp)
        choose θ hθ₁ hθ₂ using hθ
        have : ∀ j, IsIso (θ j) := fun j ↦
          have : IsIso (p.map (θ j)) := by rw [hθ₁]; infer_instance
          isIso_of_isIso_map (p := p) (θ j)
        let e : ObjectProperty.ι _ ⋙ E ≅ D₀ :=
          NatIso.ofComponents (fun j ↦ @asIso _ _ _ _ (θ j) (this j)) fun {i j} u ↦ by
            change χ _ _ u.hom ≫ θ j = θ i ≫ D₀.map u
            refine hom_ext_of_fibered (p := p) (φ j) ?_ ?_
            · rw [p.map_comp, p.map_comp, hχ₁, hθ₁, hθ₁,
                show p.map (D₀.map u) = _ from Functor.congr_hom hD u]
              simp
            · rw [Category.assoc, hθ₂, hχ₂, Category.assoc, show D₀.map u ≫ φ j = _ from hnat u,
                hθ₂]
        exact ⟨E', ⟨BasedNatIso.mkNatIso e fun j ↦
          isHomLift_of_map_eq_eqToHom (p := p) (hc j.obj) (congr_obj hD j) (hθ₁ j)⟩⟩⟩ }

end CategoryTheory.Functor
