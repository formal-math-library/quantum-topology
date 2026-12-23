import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Stacks restrict along morphisms of sites

Let `F : 𝒯 ⥤ 𝒮` preserve pullbacks and covering sieves.  Objects of a stack over `𝒮` that are given
compatibly on the members of a covering sieve of `𝒯` come from an object over the base, and the
restriction of a stack along `F` is a stack.

## Main results

* `CategoryTheory.Functor.GluesObj.exists_of_functorPushforward`.
* `CategoryTheory.Functor.isStackInGroupoids_of_restriction`.
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {𝒮 𝒯 𝒳 : Type*} [Category* 𝒮] [Category* 𝒯] [Category* 𝒳] {p : 𝒳 ⥤ 𝒮} {F : 𝒯 ⥤ 𝒮}
  {t : 𝒯} {R : Sieve t}

/-- Two maps into values of `E` come from one map into a third value. -/
def Linked (E : R.arrows.category ⥤ 𝒳) {a : 𝒳} {j j' : R.arrows.category} (π : a ⟶ E.obj j)
    (θ : a ⟶ E.obj j') : Prop :=
  ∃ (w : R.arrows.category) (α : w ⟶ j) (β : w ⟶ j') (χ : a ⟶ E.obj w),
    χ ≫ E.map α = π ∧ χ ≫ E.map β = θ

namespace Linked

variable {E : R.arrows.category ⥤ 𝒳} {a : 𝒳} {j j' j'' : R.arrows.category} {π : a ⟶ E.obj j}
  {θ θ' : a ⟶ E.obj j'} {ρ : a ⟶ E.obj j''}

theorem refl (π : a ⟶ E.obj j) : Linked E π π :=
  ⟨j, 𝟙 j, 𝟙 j, π, by simp, by simp⟩

theorem precomp (h : Linked E π θ) {a' : 𝒳} (m : a' ⟶ a) : Linked E (m ≫ π) (m ≫ θ) := by
  obtain ⟨w, α, β, χ, rfl, rfl⟩ := h
  exact ⟨w, α, β, m ≫ χ, by simp, by simp⟩

theorem postcomp (h : Linked E π θ) (v : j' ⟶ j'') : Linked E π (θ ≫ E.map v) := by
  obtain ⟨w, α, β, χ, rfl, rfl⟩ := h
  exact ⟨w, α, β ≫ v, χ, rfl, by simp⟩

/-- Members of a sieve have fibre products over every object through which they factor. -/
theorem exists_isPullback [HasPullbacks 𝒯] (j j' : R.arrows.category) {z : 𝒯}
    (f : j.obj.left ⟶ z) (f' : j'.obj.left ⟶ z) (g : z ⟶ t) (hf : f ≫ g = j.obj.hom)
    (hf' : f' ≫ g = j'.obj.hom) :
    ∃ (w : R.arrows.category) (α : w ⟶ j) (β : w ⟶ j'),
      IsPullback α.hom.left β.hom.left f f' :=
  ⟨R.arrows.categoryMk (pullback.fst f f' ≫ j.obj.hom) (R.downward_closed j.property _),
    ObjectProperty.homMk (Over.homMk (pullback.fst f f')),
    ObjectProperty.homMk (Over.homMk (pullback.snd f f') (by
      change pullback.snd f f' ≫ j'.obj.hom = pullback.fst f f' ≫ j.obj.hom
      rw [← hf, ← hf', pullback.condition_assoc])),
    .of_hasPullback f f'⟩

variable (δ : ∀ j : R.arrows.category, p.obj (E.obj j) ≅ F.obj j.obj.left)
  (hδ : ∀ {j j' : R.arrows.category} (α : j ⟶ j'),
    p.map (E.map α) ≫ (δ j').hom = (δ j).hom ≫ F.map α.hom.left)

include hδ

theorem map_comp_hom {j j' : R.arrows.category} (χ : a ⟶ E.obj j) (α : j ⟶ j') :
    p.map (χ ≫ E.map α) ≫ (δ j').hom = (p.map χ ≫ (δ j).hom) ≫ F.map α.hom.left := by
  rw [p.map_comp, Category.assoc, hδ, Category.assoc]

variable [p.IsFiberedInGroupoids] [PreservesLimitsOfShape WalkingCospan F]

/-- Maps into the value of `E` at a fibre product. -/
theorem exists_lift {w j j' : R.arrows.category} {α : w ⟶ j} {β : w ⟶ j'} {z : 𝒯}
    {f : j.obj.left ⟶ z} {f' : j'.obj.left ⟶ z} (h : IsPullback α.hom.left β.hom.left f f')
    (χ : a ⟶ E.obj j) (r : p.obj a ⟶ F.obj j'.obj.left)
    (hr : (p.map χ ≫ (δ j).hom) ≫ F.map f = r ≫ F.map f') :
    ∃ ψ : a ⟶ E.obj w, ψ ≫ E.map α = χ ∧ p.map (ψ ≫ E.map β) ≫ (δ j').hom = r := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_lift_of_fibered (p := p) (E.map α) χ
    ((h.map F).lift (p.map χ ≫ (δ j).hom) r hr ≫ (δ w).inv) (by
      rw [← cancel_mono (δ j).hom, Category.assoc, Category.assoc, hδ]
      simp)
  refine ⟨ψ, hψ', ?_⟩
  rw [map_comp_hom δ hδ, hψ]
  simp

variable [HasPullbacks 𝒯]

theorem trans (h : Linked E π θ) (h' : Linked E θ ρ) : Linked E π ρ := by
  obtain ⟨w, α, β, χ, rfl, rfl⟩ := h
  obtain ⟨w', β', γ, χ', hχ, rfl⟩ := h'
  obtain ⟨v, ε, ε', hv⟩ := exists_isPullback w w' β.hom.left β'.hom.left j'.obj.hom (Over.w β.hom)
    (Over.w β'.hom)
  obtain ⟨ψ, rfl, hψ⟩ := exists_lift δ hδ hv χ (p.map χ' ≫ (δ w').hom) (by
    rw [← map_comp_hom δ hδ, ← map_comp_hom δ hδ, hχ])
  have e : ψ ≫ E.map ε' = χ' := hom_ext_of_fibered (p := p) (E.map β')
    ((cancel_mono (δ w').hom).1 hψ) (by
      rw [hχ, Category.assoc, Category.assoc, ← E.map_comp, ← E.map_comp]
      exact congrArg (ψ ≫ E.map ·) (ObjectProperty.hom_ext _ (Over.OverMorphism.ext hv.w.symm)))
  exact ⟨v, ε ≫ α, ε' ≫ γ, ψ, by simp, by rw [E.map_comp, reassoc_of% e]⟩

/-- Maps linked to one map agree when they lie over one map. -/
theorem ext (h : Linked E π θ) (h' : Linked E π θ') (e : p.map θ = p.map θ') : θ = θ' := by
  obtain ⟨w, α, β, χ, rfl, rfl⟩ := h
  obtain ⟨w', α', β', χ', hχ, rfl⟩ := h'
  obtain ⟨v, ε, ε', hv⟩ := exists_isPullback j j' j.obj.hom j'.obj.hom (𝟙 t) (Category.comp_id _)
    (Category.comp_id _)
  have key : ∀ {w : R.arrows.category} (α : w ⟶ j) (β : w ⟶ j'),
      ∃ u : w ⟶ v, u ≫ ε = α ∧ u ≫ ε' = β := fun α β ↦
    ⟨ObjectProperty.homMk (Over.homMk (hv.lift α.hom.left β.hom.left
      ((Over.w α.hom).trans (Over.w β.hom).symm)) (by
        rw [← Over.w ε.hom, hv.lift_fst_assoc]
        exact Over.w α.hom)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hv.lift_fst _ _ _)),
      ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hv.lift_snd _ _ _))⟩
  obtain ⟨u, rfl, rfl⟩ := key α β
  obtain ⟨u', rfl, rfl⟩ := key α' β'
  have : χ ≫ E.map u = χ' ≫ E.map u' := by
    refine hom_ext_of_fibered (p := p) (E.map ε) ?_ (by simpa using hχ.symm)
    rw [← cancel_mono (δ v).hom]
    apply (hv.map F).hom_ext
    · rw [← map_comp_hom δ hδ, ← map_comp_hom δ hδ]
      simpa using congrArg (fun m ↦ p.map m ≫ (δ j).hom) hχ.symm
    · rw [← map_comp_hom δ hδ, ← map_comp_hom δ hδ]
      simpa using congrArg (· ≫ (δ j').hom) e
  simpa using congrArg (· ≫ E.map ε') this

/-- A map is linked to one over every other map to the values of `E` with the same composite to the
base. -/
theorem exists_linked (π : a ⟶ E.obj j) (r : p.obj a ⟶ F.obj j'.obj.left)
    (hr : (p.map π ≫ (δ j).hom) ≫ F.map j.obj.hom = r ≫ F.map j'.obj.hom) :
    ∃ θ : a ⟶ E.obj j', p.map θ ≫ (δ j').hom = r ∧ Linked E π θ := by
  obtain ⟨v, ε, ε', hv⟩ := exists_isPullback j j' j.obj.hom j'.obj.hom (𝟙 t) (Category.comp_id _)
    (Category.comp_id _)
  obtain ⟨ψ, hψ, hψ'⟩ := exists_lift δ hδ hv π r hr
  exact ⟨ψ ≫ E.map ε', hψ', v, ε, ε', ψ, hψ, rfl⟩

end Linked

variable [p.IsFiberedInGroupoids] [HasPullbacks 𝒯] [PreservesLimitsOfShape WalkingCospan F]

set_option backward.isDefEq.respectTransparency.types false in
/-- Objects given compatibly on the members of a sieve whose image under `F` is covering come from
an object over the base. -/
theorem GluesObj.exists_of_functorPushforward {J : GrothendieckTopology 𝒮} (ho : p.GluesObj J)
    (hR : R.functorPushforward F ∈ J (F.obj t)) {E : R.arrows.category ⥤ 𝒳}
    (δ : ∀ j : R.arrows.category, p.obj (E.obj j) ≅ F.obj j.obj.left)
    (hδ : ∀ {j j' : R.arrows.category} (α : j ⟶ j'),
      p.map (E.map α) ≫ (δ j').hom = (δ j).hom ≫ F.map α.hom.left) :
    ∃ (b : 𝒳) (hb : p.obj b = F.obj t) (φ : ∀ j, E.obj j ⟶ b),
      (∀ j, p.map (φ j) = (δ j).hom ≫ F.map j.obj.hom ≫ eqToHom hb.symm) ∧
      ∀ {i j : R.arrows.category} (u : i ⟶ j), E.map u ≫ φ j = φ i := by
  have h₀ : ∀ i : (R.functorPushforward F).arrows.category, ∃ (j : R.arrows.category)
      (s : i.obj.left ⟶ F.obj j.obj.left), s ≫ F.map j.obj.hom = i.obj.hom := fun i ↦ by
    obtain ⟨z, g, s, hg, hs⟩ := i.property
    exact ⟨R.arrows.categoryMk g hg, s, hs.symm⟩
  choose jj s hs using h₀
  have h₁ : ∀ i, ∃ (P : 𝒳) (π : P ⟶ E.obj (jj i)), p.IsHomLift (s i ≫ (δ (jj i)).inv) π :=
    fun i ↦ IsFiberedInGroupoids.exists_lift (p := p) (s i ≫ (δ (jj i)).inv)
  choose P π hπ using h₁
  have hP : ∀ i, p.obj (P i) = i.obj.left := fun i ↦
    IsHomLift.domain_eq p (s i ≫ (δ (jj i)).inv) (π i)
  have hπ' : ∀ i, p.map (π i) ≫ (δ (jj i)).hom = eqToHom (hP i) ≫ s i := fun i ↦ by
    rw [IsHomLift.fac' p (s i ≫ (δ (jj i)).inv) (π i)]
    simp
  have h₂ : ∀ (i i' : (R.functorPushforward F).arrows.category) (u : i ⟶ i'),
      ∃ ν : P i ⟶ P i', p.map ν = eqToHom (hP i) ≫ u.hom.left ≫ eqToHom (hP i').symm ∧
        Linked E (π i) (ν ≫ π i') := fun i i' u ↦ by
    obtain ⟨θ, hθ, hl⟩ := Linked.exists_linked δ hδ (j' := jj i') (π i)
      (eqToHom (hP i) ≫ u.hom.left ≫ s i') (by
        rw [hπ', Category.assoc, Category.assoc, Category.assoc, hs, hs, Over.w u.hom])
    obtain ⟨ν, hν, rfl⟩ := exists_lift_of_fibered (p := p) (π i') θ
      (eqToHom (hP i) ≫ u.hom.left ≫ eqToHom (hP i').symm) (by
        rw [← cancel_mono (δ (jj i')).hom, hθ, Category.assoc, hπ']
        simp)
    exact ⟨ν, hν, hl⟩
  choose ν hν hl using h₂
  have huniq : ∀ {i i'} {n n' : P i ⟶ P i'}, p.map n = p.map n' → Linked E (π i) (n ≫ π i') →
      Linked E (π i) (n' ≫ π i') → n = n' := fun {i i' n n'} h hn hn' ↦
    hom_ext_of_fibered (p := p) (π i') h (hn.ext δ hδ hn' (by rw [p.map_comp, h, p.map_comp]))
  let E' : (R.functorPushforward F).arrows.category ⥤ 𝒳 :=
    { obj := P
      map := fun {i i'} u ↦ ν i i' u
      map_id := fun i ↦ huniq (by rw [hν]; simp) (hl _ _ _) (by
        rw [Category.id_comp]
        exact .refl _)
      map_comp := fun {i i' i''} u u' ↦ huniq (by rw [p.map_comp, hν, hν, hν]; simp) (hl _ _ _) (by
        rw [Category.assoc]
        exact (hl i i' u).trans δ hδ ((hl i' i'' u').precomp _)) }
  obtain ⟨b, hb, φ, hφ, -, hnat⟩ := ho (R.functorPushforward F) hR E'
    (Functor.ext hP fun i i' u ↦ hν i i' u)
    fun _ _ _ ↦ IsFiberedInGroupoids.isStronglyCartesian (p := p) _
  let ii (j : R.arrows.category) : (R.functorPushforward F).arrows.category :=
    (R.functorPushforward F).arrows.categoryMk (F.map j.obj.hom)
      (R.image_mem_functorPushforward F j.property)
  have h₃ : ∀ j, ∃ θ : P (ii j) ⟶ E.obj j, p.map θ ≫ (δ j).hom = eqToHom (hP (ii j)) ∧
      Linked E (π (ii j)) θ := fun j ↦ Linked.exists_linked δ hδ (π (ii j)) _ (by
    rw [hπ', Category.assoc, hs]
    rfl)
  choose θ hθ hθ' using h₃
  have hθiso : ∀ j, IsIso (θ j) := fun j ↦ by
    have : IsIso (p.map (θ j)) := by
      rw [← Category.comp_id (p.map (θ j)), ← (δ j).hom_inv_id, ← Category.assoc, hθ]
      infer_instance
    exact isIso_of_isIso_map (p := p) (θ j)
  refine ⟨b, hb, fun j ↦ CategoryTheory.inv (θ j) ≫ φ (ii j), fun j ↦ ?_, fun {j j'} v ↦ ?_⟩
  · rw [← cancel_epi (p.map (θ j)), ← p.map_comp, IsIso.hom_inv_id_assoc, hφ,
      ← Category.assoc (p.map (θ j)), hθ]
    rfl
  · let u : ii j ⟶ ii j' := ObjectProperty.homMk (Over.homMk (F.map v.hom.left) (by
      change F.map v.hom.left ≫ F.map j'.obj.hom = F.map j.obj.hom
      rw [← F.map_comp, Over.w v.hom]))
    have e : θ j ≫ E.map v = ν _ _ u ≫ θ j' :=
      ((hθ' j).postcomp v).ext δ hδ ((hl _ _ u).trans δ hδ ((hθ' j').precomp _)) (by
        rw [← cancel_mono (δ j').hom, p.map_comp, Category.assoc, hδ, reassoc_of% hθ j, p.map_comp,
          Category.assoc, hθ, hν]
        simp [u])
    rw [← cancel_epi (θ j), reassoc_of% e, IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc]
    exact hnat u

section Restriction

variable {𝒴 : Type*} [Category* 𝒴] {q : 𝒴 ⥤ 𝒯} {Φ : 𝒴 ⥤ 𝒳}

omit [p.IsFiberedInGroupoids] [PreservesLimitsOfShape WalkingCospan F] in
/-- A category fibred in groupoids over a category with pullbacks has them. -/
theorem exists_isPullback_map [q.IsFiberedInGroupoids] {a b c : 𝒴} (f : a ⟶ c) (g : b ⟶ c) :
    ∃ (d : 𝒴) (f' : d ⟶ a) (g' : d ⟶ b), f' ≫ f = g' ≫ g ∧
      IsPullback (q.map f') (q.map g') (q.map f) (q.map g) := by
  obtain ⟨d, f', hf'⟩ :=
    IsFiberedInGroupoids.exists_lift (p := q) (pullback.fst (q.map f) (q.map g))
  have hd := IsHomLift.domain_eq q (pullback.fst (q.map f) (q.map g)) f'
  have hf := IsHomLift.fac' q (pullback.fst (q.map f) (q.map g)) f'
  obtain ⟨g', hg', h⟩ := exists_lift_of_fibered (p := q) g (f' ≫ f)
    (eqToHom hd ≫ pullback.snd (q.map f) (q.map g)) (by
      rw [q.map_comp, hf]
      simp [pullback.condition])
  refine ⟨d, f', g', h.symm, ?_⟩
  rw [hf, hg', eqToHom_refl, Category.comp_id]
  exact (IsPullback.of_hasPullback (q.map f) (q.map g)).of_iso (eqToIso hd.symm) (Iso.refl _)
    (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp) (by simp)

variable (δ : ∀ a, p.obj (Φ.obj a) ≅ F.obj (q.obj a))
  (hδ : ∀ {a b : 𝒴} (f : a ⟶ b),
    p.map (Φ.map f) ≫ (δ b).hom = (δ a).hom ≫ F.map (q.map f))

include hδ

/-- Compatible maps from the members of a sieve agree after maps of `𝒳` with one composite. -/
theorem comp_map_eq_of_compatible [q.IsFiberedInGroupoids] {a b : 𝒴} {R : Sieve (q.obj a)}
    {m : ∀ (c : 𝒴) (φ : c ⟶ a), R (q.map φ) → (c ⟶ b)}
    (hm : ∀ (c c' : 𝒴) (ψ : c' ⟶ c) φ h, ψ ≫ m c φ h =
      m c' (ψ ≫ φ) (by rw [q.map_comp]; exact R.downward_closed h _))
    {x : 𝒳} {c c' : 𝒴} {φ : c ⟶ a} {φ' : c' ⟶ a} (h : R (q.map φ)) (h' : R (q.map φ'))
    {χ : x ⟶ Φ.obj c} {χ' : x ⟶ Φ.obj c'} (e : χ ≫ Φ.map φ = χ' ≫ Φ.map φ') :
    χ ≫ Φ.map (m c φ h) = χ' ≫ Φ.map (m c' φ' h') := by
  obtain ⟨d, f, f', hf, hd⟩ := exists_isPullback_map (q := q) φ φ'
  have hw : (p.map χ ≫ (δ c).hom) ≫ F.map (q.map φ) =
      (p.map χ' ≫ (δ c').hom) ≫ F.map (q.map φ') := by
    rw [Category.assoc, ← hδ, Category.assoc, ← hδ, ← Category.assoc, ← p.map_comp, e, p.map_comp,
      Category.assoc]
  obtain ⟨ψ, hψ, rfl⟩ := exists_lift_of_fibered (p := p) (Φ.map f) χ
    ((hd.map F).lift _ _ hw ≫ (δ d).inv) (by
      rw [← cancel_mono (δ c).hom, Category.assoc, Category.assoc, hδ]
      simp)
  obtain rfl : ψ ≫ Φ.map f' = χ' := by
    refine hom_ext_of_fibered (p := p) (Φ.map φ') ?_ ?_
    · rw [← cancel_mono (δ c').hom, p.map_comp, Category.assoc, hδ, hψ]
      simp
    · rw [← e, Category.assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, hf]
  have mcongr : ∀ {φ φ' : d ⟶ a} (_ : φ = φ') (h : R (q.map φ)) (h' : R (q.map φ')),
      m d φ h = m d φ' h' := by
    rintro φ _ rfl h h'
    rfl
  rw [Category.assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, hm, hm, mcongr hf]

variable [F.Faithful] [Φ.Full] [Φ.Faithful]

/-- Maps glue along the covering sieves of `𝒯`. -/
theorem GluesHom.restrict [q.IsFiberedInGroupoids] {J : GrothendieckTopology 𝒮}
    {K : GrothendieckTopology 𝒯} (hp : p.GluesHom J) (hF : CoverPreserving K J F) :
    q.GluesHom K := by
  intro a b g R hR m hbase hnat
  have hex : ∀ (x : 𝒳) (ψ : x ⟶ Φ.obj a),
      (R.functorPushforward F).pullback (δ a).hom (p.map ψ) →
      ∃ (c : 𝒴) (φ : c ⟶ a) (_ : R (q.map φ)) (χ : x ⟶ Φ.obj c), χ ≫ Φ.map φ = ψ := by
    rintro x ψ ⟨z, f, s, hf, hs⟩
    obtain ⟨c, φ, hφ⟩ := IsFiberedInGroupoids.exists_lift (p := q) f
    have hc := IsHomLift.domain_eq q f φ
    have hφ' := IsHomLift.fac' q f φ
    obtain ⟨χ, -, hχ⟩ := exists_lift_of_fibered (p := p) (Φ.map φ) ψ
      (s ≫ F.map (eqToHom hc.symm) ≫ (δ c).inv) (by
        rw [← cancel_mono (δ a).hom, hs, Category.assoc, hδ, hφ']
        simp only [Category.assoc, Iso.inv_hom_id_assoc, ← F.map_comp, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp, Category.comp_id])
    refine ⟨c, φ, ?_, χ, hχ⟩
    rw [hφ', eqToHom_refl, Category.comp_id]
    exact R.downward_closed hf _
  choose c φ hφ χ hχ using hex
  have hM : ∀ {x : 𝒳} {ψ : x ⟶ Φ.obj a} (h : (R.functorPushforward F).pullback (δ a).hom (p.map ψ))
      {c' : 𝒴} {φ' : c' ⟶ a} (h' : R (q.map φ')) {χ' : x ⟶ Φ.obj c'}, χ' ≫ Φ.map φ' = ψ →
      χ x ψ h ≫ Φ.map (m _ _ (hφ x ψ h)) = χ' ≫ Φ.map (m _ _ h') := fun h _ _ h' _ e ↦
    comp_map_eq_of_compatible δ hδ hnat _ _ ((hχ _ _ h).trans e.symm)
  obtain ⟨n, ⟨hn, hn'⟩, hu⟩ := hp ((δ a).hom ≫ F.map g ≫ (δ b).inv)
    ((R.functorPushforward F).pullback (δ a).hom) (J.pullback_stable _ (hF.cover_preserve hR))
    (fun x ψ h ↦ χ x ψ h ≫ Φ.map (m _ _ (hφ x ψ h)))
    (fun x ψ h ↦ by
      rw [← cancel_mono (δ b).hom, p.map_comp, Category.assoc, hδ, hbase, F.map_comp,
        ← reassoc_of% hδ, ← Category.assoc, ← p.map_comp, hχ]
      simp)
    fun x x' ξ ψ h ↦ by
      rw [← Category.assoc]
      exact (hM _ _ (by rw [Category.assoc, hχ])).symm
  obtain ⟨n, rfl⟩ := Φ.map_surjective n
  refine ⟨n, ⟨F.map_injective ?_, fun c φ h ↦ Φ.map_injective ?_⟩, fun n' hn₁ ↦
    Φ.map_injective (hu _ ⟨?_, fun x ψ h ↦ ?_⟩)⟩
  · rw [← cancel_epi (δ a).hom, ← hδ, hn]
    simp
  · have h' : (R.functorPushforward F).pullback (δ a).hom (p.map (Φ.map φ)) := by
      change R.functorPushforward F (p.map (Φ.map φ) ≫ (δ a).hom)
      rw [hδ]
      exact (R.functorPushforward F).downward_closed (R.image_mem_functorPushforward F h) _
    rw [Φ.map_comp, hn' _ _ h', hM h' h (χ' := 𝟙 _) (Category.id_comp _), Category.id_comp]
  · rw [← cancel_mono (δ b).hom, hδ, hn₁.1]
    simp
  · rw [← hn₁.2, Φ.map_comp, reassoc_of% hχ]

variable (hΦ : ∀ (t : 𝒯) (x : 𝒳) (hx : p.obj x = F.obj t), ∃ (a : 𝒴) (ha : q.obj a = t)
  (ε : Φ.obj a ≅ x), p.map ε.hom ≫ eqToHom hx = (δ a).hom ≫ F.map (eqToHom ha))

include hΦ

omit [HasPullbacks 𝒯] [PreservesLimitsOfShape WalkingCospan F] in
/-- The restriction along `F` is fibred in groupoids. -/
theorem isFiberedInGroupoids_of_restriction : q.IsFiberedInGroupoids where
  exists_lift {a t} f := by
    obtain ⟨x, ψ, hψ⟩ := IsFiberedInGroupoids.exists_lift (p := p) (F.map f ≫ (δ a).inv)
    have hx := IsHomLift.domain_eq p (F.map f ≫ (δ a).inv) ψ
    obtain ⟨b, hb, ε, hε⟩ := hΦ t x hx
    refine ⟨b, Φ.preimage (ε.hom ≫ ψ), IsHomLift.of_fac' q _ _ hb rfl (F.map_injective ?_)⟩
    rw [← cancel_epi (δ b).hom, ← hδ, Φ.map_preimage, p.map_comp,
      IsHomLift.fac' p (F.map f ≫ (δ a).inv) ψ, F.map_comp, ← reassoc_of% hε]
    simp
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := .map φ
      universal_property' := fun {a'} g f' _ ↦ by
        have hf : g ≫ q.map φ = q.map f' := IsHomLift.eq_of_isHomLift q _ f'
        obtain ⟨χ, hχ, hχ'⟩ := exists_lift_of_fibered (p := p) (Φ.map φ) (Φ.map f')
          ((δ a').hom ≫ F.map g ≫ (δ a).inv) (by
            rw [← cancel_mono (δ b).hom, hδ, ← hf, Category.assoc, hδ]
            simp)
        obtain ⟨χ, rfl⟩ := Φ.map_surjective χ
        have hg : q.map χ = g := F.map_injective (by
          rw [← cancel_epi (δ a').hom, ← hδ, hχ]
          simp)
        refine ⟨χ, ⟨hg ▸ IsHomLift.map χ, Φ.map_injective (by rw [Φ.map_comp, hχ'])⟩,
          fun χ₁ ⟨h₁, h₂⟩ ↦ Φ.map_injective (hom_ext_of_fibered (p := p) (Φ.map φ) ?_ ?_)⟩
        · rw [← cancel_mono (δ a).hom, hδ, hδ, hg, ← IsHomLift.eq_of_isHomLift q g χ₁]
        · rw [← Φ.map_comp, h₂, hχ'] }

/-- Objects glue along the covering sieves of `𝒯`. -/
theorem GluesObj.restrict {J : GrothendieckTopology 𝒮} {K : GrothendieckTopology 𝒯}
    (hp : p.GluesObj J) (hF : CoverPreserving K J F) : q.GluesObj K := by
  intro t R hR D hD _
  have hq := isFiberedInGroupoids_of_restriction δ hδ hΦ
  have hj : ∀ j : R.arrows.category, q.obj (D.obj j) = j.obj.left := fun j ↦ congr_obj hD j
  have hα : ∀ {j j' : R.arrows.category} (α : j ⟶ j'),
      q.map (D.map α) = eqToHom (hj j) ≫ α.hom.left ≫ eqToHom (hj j').symm :=
    fun α ↦ congr_hom hD α
  obtain ⟨b, hb, φ, hφ, hnat⟩ := hp.exists_of_functorPushforward (hF.cover_preserve hR)
    (E := D ⋙ Φ) (fun j ↦ δ (D.obj j) ≪≫ F.mapIso (eqToIso (hj j))) fun {j j'} α ↦ by
      change p.map (Φ.map (D.map α)) ≫ (δ _).hom ≫ F.map _ = ((δ _).hom ≫ F.map _) ≫ F.map _
      rw [← Category.assoc, hδ, hα, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp]
      simp
  obtain ⟨a, ha, ε, hε⟩ := hΦ t b hb
  refine ⟨a, ha, fun j ↦ Φ.preimage (φ j ≫ ε.inv), fun j ↦ F.map_injective ?_,
    fun _ ↦ hq.isStronglyCartesian _, fun {i j} u ↦ Φ.map_injective ?_⟩
  · have h : p.map ε.inv ≫ (δ a).hom = eqToHom hb ≫ F.map (eqToHom ha.symm) := by
      rw [← cancel_epi (p.map ε.hom), ← p.map_comp_assoc, ε.hom_inv_id, reassoc_of% hε,
        ← F.map_comp]
      simp
    rw [← cancel_epi (δ (D.obj j)).hom, ← hδ, Φ.map_preimage, p.map_comp, hφ, Category.assoc, h]
    simp
  · rw [Φ.map_comp, Φ.map_preimage, Φ.map_preimage, ← Category.assoc]
    exact congrArg (· ≫ ε.inv) (hnat u)

/-- **Restriction of a stack.** Let `F` preserve pullbacks and covering sieves.  The restriction
along `F` of a category in which maps and objects glue is a stack. -/
theorem isStackInGroupoids_of_restriction {J : GrothendieckTopology 𝒮}
    {K : GrothendieckTopology 𝒯} (hm : p.GluesHom J) (ho : p.GluesObj J)
    (hF : CoverPreserving K J F) : q.IsStackInGroupoids K :=
  have := isFiberedInGroupoids_of_restriction δ hδ hΦ
  isStackInGroupoids_of_descent (hm.restrict δ hδ hF) (ho.restrict δ hδ hΦ hF)

end Restriction

end CategoryTheory.Functor
