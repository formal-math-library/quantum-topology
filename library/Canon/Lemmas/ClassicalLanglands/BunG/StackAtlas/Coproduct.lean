/-
Fibre products with a disjoint union of objects of a stack.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Glue

/-!
# Fibre products with a disjoint union

If the fibre products of all members of a family with an object exist, then the fibre product of
their disjoint union exists and is the disjoint union of the fibre products.  So a disjoint union
of smooth morphisms from schemes to a stack is smooth, and it is surjective if they are jointly
surjective.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {B : Scheme.{u}} {𝒳 : Type w} [Category.{u} 𝒳] {p : 𝒳 ⥤ Over B}
  {J : GrothendieckTopology (Over B)} {ι : Type u} {x : ι → 𝒳} {a : 𝒳} {m : ∀ i, x i ⟶ a}

/-- A map into a disjoint union cuts its source into the preimages of the pieces. -/
theorem exists_isDisjointCover_lift [p.IsFiberedInGroupoids]
    (hm : IsDisjointCover fun i => (p.map (m i)).left) {z : 𝒳} (f : z ⟶ a) :
    ∃ (y : ι → 𝒳) (r : ∀ i, y i ⟶ z) (l : ∀ i, y i ⟶ x i),
      IsDisjointCover (fun i => (p.map (r i)).left) ∧ ∀ i, l i ≫ m i = r i ≫ f := by
  have := fun i => hm.isOpenImmersion i
  let q (i : ι) : Over.mk (pullback.fst (p.map f).left (p.map (m i)).left ≫ (p.obj z).hom) ⟶
      p.obj z := Over.homMk (pullback.fst (p.map f).left (p.map (m i)).left) rfl
  have hq := hm.pullback (p.map f).left
  choose r hr using fun i => exists_restrict p z (q i)
  choose e he hmap using hr
  have hleft (i : ι) : (p.map (e i)).left = (eqToHom (he i)).left ≫ (q i).left := by
    rw [hmap]; rfl
  have hiso (i : ι) : IsIso (eqToHom (he i)).left :=
    inferInstanceAs (IsIso ((Over.forget B).map (eqToHom (he i))))
  choose l hl using fun i => exists_lift_of_range_subset (p := p) (m i) (e i ≫ f) (by
    rw [Functor.map_comp, Over.comp_left, hleft, Category.assoc]
    rintro _ ⟨s, rfl⟩
    refine ⟨pullback.snd (p.map f).left (p.map (m i)).left ((eqToHom (he i)).left s), ?_⟩
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← pullback.condition]
    rfl)
  refine ⟨r, e, l, ⟨fun i => ?_, fun {i j s t} h => ?_, fun s => ?_⟩, hl⟩
  · rw [hleft]
    have : IsOpenImmersion (q i).left := hq.isOpenImmersion i
    exact IsOpenImmersion.comp _ (q i).left
  · refine hq.eq_of_mem (a := (eqToHom (he i)).left s) (b := (eqToHom (he j)).left t) ?_
    simpa only [hleft, Scheme.Hom.comp_apply, q, Over.homMk_left] using h
  · obtain ⟨i, t, ht⟩ := hq.exists_mem s
    refine ⟨i, (CategoryTheory.inv (eqToHom (he i)).left) t, ?_⟩
    rw [hleft, ← Scheme.Hom.comp_apply, IsIso.inv_hom_id_assoc]
    exact ht

/-- **Products distribute over disjoint unions**: the disjoint union of the products of the
members with `t` is a product of the disjoint union with `t`. -/
theorem exists_product_of_isDisjointCover (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) (hm : IsDisjointCover fun i => (p.map (m i)).left)
    {t : 𝒳} {c : ι → 𝒳} (φ : ∀ i, c i ⟶ x i) (ψ : ∀ i, c i ⟶ t)
    (hc : ∀ i, IsLimit (BinaryFan.mk (φ i) (ψ i))) :
    ∃ (d : 𝒳) (n : ∀ i, c i ⟶ d) (Φ : d ⟶ a) (Ψ : d ⟶ t),
      IsDisjointCover (fun i => (p.map (n i)).left) ∧ (∀ i, n i ≫ Φ = φ i ≫ m i) ∧
        (∀ i, n i ≫ Ψ = ψ i) ∧ Nonempty (IsLimit (BinaryFan.mk Φ Ψ)) := by
  have := hp.toIsFiberedInGroupoids
  have := fun i => hm.isOpenImmersion i
  obtain ⟨d, n, hn⟩ := exists_isDisjointCover hp hJ c
  have := fun i => hn.isOpenImmersion i
  obtain ⟨Φ, hΦ, -⟩ := existsUnique_desc hp hJ hn fun i => φ i ≫ m i
  obtain ⟨Ψ, hΨ, -⟩ := existsUnique_desc hp hJ hn ψ
  have key (z : 𝒳) (f : z ⟶ a) (g : z ⟶ t) : ∃! χ : z ⟶ d, χ ≫ Φ = f ∧ χ ≫ Ψ = g := by
    obtain ⟨y, r, l, hr, hl⟩ := exists_isDisjointCover_lift hm f
    choose k hk₁ hk₂ using fun i => ((BinaryFan.IsLimit.lift' (hc i) (l i) (r i ≫ g)).exists_of_subtype :
      ∃ k, k ≫ φ i = l i ∧ k ≫ ψ i = r i ≫ g)
    replace hk₁ : ∀ i, k i ≫ φ i = l i := hk₁
    replace hk₂ : ∀ i, k i ≫ ψ i = r i ≫ g := hk₂
    obtain ⟨χ, hχ, hχu⟩ := existsUnique_desc hp hJ hr fun i => k i ≫ n i
    refine ⟨χ, ⟨?_, ?_⟩, fun χ' ⟨h₁, h₂⟩ => hχu χ' fun i => ?_⟩
    · refine (existsUnique_desc hp hJ hr fun i => r i ≫ f).unique (fun i => ?_) fun i => rfl
      rw [reassoc_of% hχ i, hΦ, reassoc_of% hk₁ i, hl]
    · refine (existsUnique_desc hp hJ hr fun i => r i ≫ g).unique (fun i => ?_) fun i => rfl
      rw [reassoc_of% hχ i, hΨ, hk₂]
    · obtain ⟨k', hk'⟩ := exists_lift_of_range_subset (p := p) (n i) (r i ≫ χ') (by
        rintro _ ⟨s, rfl⟩
        obtain ⟨j, s', hs'⟩ := hn.exists_mem ((p.map (r i ≫ χ')).left s)
        have hij : j = i := hm.eq_of_mem (a := (p.map (φ j)).left s') (b := (p.map (l i)).left s) (by
          simp only [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Functor.map_comp, ← hΦ, hl]
          rw [Functor.map_comp, Over.comp_left, Scheme.Hom.comp_apply, hs', ← h₁,
            ← Category.assoc (r i), Functor.map_comp (f := r i ≫ χ'), Over.comp_left,
            Scheme.Hom.comp_apply])
        subst hij
        exact ⟨s', hs'⟩)
      have h₁' : k' ≫ φ i = l i := hom_ext_of_mono (p := p) (m i) (by
        rw [Category.assoc, ← hΦ, reassoc_of% hk', h₁, hl])
      have h₂' : k' ≫ ψ i = r i ≫ g := by rw [← hΨ, reassoc_of% hk', h₂]
      rw [← hk', BinaryFan.IsLimit.hom_ext (hc i) (h₁'.trans (hk₁ i).symm)
        (h₂'.trans (hk₂ i).symm)]
  exact ⟨d, n, Φ, Ψ, hn, hΦ, hΨ, ⟨BinaryFan.IsLimit.mk _ (fun f g => (key _ f g).choose)
    (fun f g => (key _ f g).choose_spec.1.1) (fun f g => (key _ f g).choose_spec.1.2)
    (fun f g χ h₁ h₂ => (key _ f g).choose_spec.2 χ ⟨h₁, h₂⟩)⟩⟩

/-- A disjoint union of objects representable with a property local at the source is representable
with this property. -/
theorem isSchematicAt_of_isDisjointCover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) (hm : IsDisjointCover fun i => (p.map (m i)).left)
    (h : ∀ i, p.IsSchematicAt P (x i)) : p.IsSchematicAt P a := fun t => by
  choose c φ ψ hc hψ using fun i => h i t
  obtain ⟨d, n, Φ, Ψ, hn, -, hΨ, hd⟩ :=
    exists_product_of_isDisjointCover hp hJ hm φ ψ fun i => (hc i).some
  refine ⟨d, Φ, Ψ, hd, ?_⟩
  rw [IsZariskiLocalAtSource.iff_of_openCover (P := P)
    (Scheme.Cover.mkOfCovers ι _ (fun i => (p.map (n i)).left) hn.exists_mem hn.isOpenImmersion)]
  intro i
  change P ((p.map (n i)).left ≫ (p.map Ψ).left)
  have e : n i ≫ Ψ = ψ i := hΨ i
  rw [← Over.comp_left, ← Functor.map_comp]
  exact (congrArg (fun v => P (p.map v).left) e).mpr (hψ i)

/-- If in addition every point of every test scheme lies in the image of an object mapping to
some member, then the disjoint union is surjective. -/
theorem isSchematicAt_inf_surjective_of_isDisjointCover {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] (hp : p.IsStackInGroupoids J)
    (hJ : Scheme.zariskiTopology.over B ≤ J) (hm : IsDisjointCover fun i => (p.map (m i)).left)
    (h : ∀ i, p.IsSchematicAt P (x i))
    (hsurj : ∀ (t : 𝒳) (s : (p.obj t).left), ∃ (i : ι) (c : 𝒳) (_ : c ⟶ x i) (g : c ⟶ t),
      s ∈ Set.range (p.map g).left) :
    p.IsSchematicAt (P ⊓ @Surjective) a := fun t => by
  obtain ⟨d, Φ, Ψ, ⟨hd⟩, hΨ⟩ := isSchematicAt_of_isDisjointCover hp hJ hm h t
  refine ⟨d, Φ, Ψ, ⟨hd⟩, hΨ, ⟨fun s => ?_⟩⟩
  obtain ⟨i, c, f, g, z, hz⟩ := hsurj t s
  obtain ⟨l, -, hl⟩ := BinaryFan.IsLimit.lift' hd (f ≫ m i) g
  replace hl : l ≫ Ψ = g := hl
  refine ⟨(p.map l).left z, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, ← Functor.map_comp, hl]
  exact hz

end CategoryTheory.Functor
