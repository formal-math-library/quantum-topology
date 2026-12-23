import Canon.Lemmas.ClassicalLanglands.BunG.StackAtlas.Lifts
import Canon.Lemmas.CategoryTheory.FiberedCategory.StackCriterion

/-!
# Objects of a stack with a map from their total space

Let the objects `a` of a category fibred in groupoids over a site have total spaces `E a` over their
bases that are compatible with base change, for example torsors. For a sheaf `X`, the maps from the
total spaces to `X` glue. So the objects `a` with a map from `E a` to `X` glue, if the objects `a`
do.

## Main results

* `CategoryTheory.Functor.existsUnique_total_glue`: maps from the total spaces to `X` glue.
* `CategoryTheory.Functor.GluesHom.costructuredArrow`,
  `CategoryTheory.Functor.GluesObj.costructuredArrow`: the objects with a map from their total space
  to `X`, and the maps between them, glue.
-/

noncomputable section

open CategoryTheory Limits

namespace CategoryTheory.Functor

open IsFiberedInGroupoids

variable {𝒮 𝒳 : Type*} [Category* 𝒮] [Category* 𝒳] {p E : 𝒳 ⥤ 𝒮} [p.IsFiberedInGroupoids]
  {π : E ⟶ p} (hπ : ∀ {a b : 𝒳} (f : a ⟶ b), IsPullback (E.map f) (π.app a) (π.app b) (p.map f))
  {J : GrothendieckTopology 𝒮} {X : 𝒮} {a : 𝒳} {R : Sieve (p.obj a)}

include hπ

/-- Maps from the total spaces glue along covering sieves. -/
theorem existsUnique_total_glue (hX : Presieve.IsSheaf J (yoneda.obj X)) (hR : R ∈ J (p.obj a))
    (m : ∀ (c : 𝒳) (φ : c ⟶ a), R (p.map φ) → (E.obj c ⟶ X))
    (hm : ∀ (c c' : 𝒳) (ψ : c' ⟶ c) φ h, E.map ψ ≫ m c φ h =
      m c' (ψ ≫ φ) (by rw [p.map_comp]; exact R.downward_closed h _)) :
    ∃! n : E.obj a ⟶ X, ∀ c φ h, E.map φ ≫ n = m c φ h := by
  have mcongr : ∀ {c : 𝒳} {φ φ' : c ⟶ a} (_ : φ = φ') (h : R (p.map φ)) (h' : R (p.map φ')),
      m c φ h = m c φ' h' := by
    rintro c φ _ rfl h h'
    rfl
  have hex {U : 𝒮} (g : U ⟶ E.obj a) (hg : R.pullback (π.app a) g) :
      ∃ (c : 𝒳) (φ : c ⟶ a) (h : R (p.map φ)) (l : U ⟶ E.obj c), l ≫ E.map φ = g ∧
        ∀ (c' : 𝒳) (φ' : c' ⟶ a) (h' : R (p.map φ')) (l' : U ⟶ E.obj c'),
          l' ≫ E.map φ' = g → l ≫ m c φ h = l' ≫ m c' φ' h' := by
    obtain ⟨c, φ, rfl, hφ⟩ := exists_restrict p a (g ≫ π.app a)
    rw [eqToHom_refl, Category.id_comp] at hφ
    let l := (hπ φ).lift g (𝟙 _) (by rw [hφ, Category.id_comp])
    refine ⟨c, φ, by rw [hφ]; exact hg, l, (hπ φ).lift_fst _ _ _, fun c' φ' h' l' hl' ↦ ?_⟩
    obtain ⟨ψ, ⟨hψ, hψ'⟩, -⟩ := existsUnique_lift (p := p) φ' φ (l' ≫ π.app c')
      (by rw [Category.assoc, ← π.naturality, reassoc_of% hl', hφ])
    have hl : l ≫ E.map ψ = l' := by
      refine (hπ φ').hom_ext ?_ ?_
      · rw [Category.assoc, ← E.map_comp, hψ', hl', (hπ φ).lift_fst]
      · rw [Category.assoc, π.naturality, (hπ φ).lift_snd_assoc, hψ, Category.id_comp]
    rw [← hl, Category.assoc, hm]
    exact congrArg (l ≫ ·) (mcongr hψ'.symm _ _)
  choose c φ h l hl hx using @hex
  obtain ⟨n, hn, hu⟩ := hX _ (J.pullback_stable (π.app a) hR)
    (fun U g hg ↦ l g hg ≫ m _ (φ g hg) (h g hg))
    (Presieve.compatible_iff_sieveCompatible _ |>.2 fun U V g k hg ↦ by
      refine (hx (k ≫ g) _ _ (φ g hg) (h g hg) (k ≫ l g hg)
        (by rw [Category.assoc, hl])).trans (Category.assoc _ _ _))
  refine ⟨n, fun c' φ' h' ↦ ?_, fun n' hn' ↦ hu n' fun U g hg ↦ ?_⟩
  · have hg : R.pullback (π.app a) (E.map φ') := by
      rw [Sieve.pullback_apply, π.naturality]
      exact R.downward_closed h' _
    exact (hn _ hg).trans ((hx _ hg _ φ' h' (𝟙 _) (Category.id_comp _)).trans (Category.id_comp _))
  · change g ≫ n' = l g hg ≫ m _ (φ g hg) (h g hg)
    rw [← hn', reassoc_of% hl g hg]

omit hπ in
variable (p E X) in
/-- The objects with a map from their total space to `X` form a category fibred in groupoids. -/
instance : (CostructuredArrow.proj E X ⋙ p).IsFiberedInGroupoids where
  exists_lift {a U} f := by
    obtain ⟨b, φ, rfl, hφ⟩ := exists_restrict p a.left f
    obtain rfl : p.map φ = f := hφ.trans (Category.id_comp _)
    let ψ : CostructuredArrow.mk (E.map φ ≫ a.hom) ⟶ a := CostructuredArrow.homMk φ
    exact ⟨_, ψ, IsHomLift.map ψ⟩
  isStronglyCartesian {a b} φ :=
    { toIsHomLift := .map φ
      universal_property' := fun {a'} g f' hf' ↦ by
        obtain ⟨χ, ⟨hχ, hχ'⟩, hu⟩ := existsUnique_lift (p := p) φ.left f'.left g
          (@IsHomLift.eq_of_isHomLift _ _ _ _ (CostructuredArrow.proj E X ⋙ p) _ _ _ f' hf')
        let ψ : a' ⟶ a := CostructuredArrow.homMk χ (by
          rw [← CostructuredArrow.w f', ← hχ', E.map_comp, Category.assoc, CostructuredArrow.w φ])
        have hψ : (CostructuredArrow.proj E X ⋙ p).map ψ = g := hχ
        refine ⟨ψ, ⟨hψ ▸ IsHomLift.map ψ, CostructuredArrow.hom_ext _ _ hχ'⟩, fun ψ' ⟨h, h'⟩ ↦
          CostructuredArrow.hom_ext _ _ (hu _ ⟨?_, congr(($h').left)⟩)⟩
        exact (IsHomLift.eq_of_isHomLift (CostructuredArrow.proj E X ⋙ p) g ψ').symm }

/-- Maps between objects with a map from their total space to `X` glue, if those between the objects
glue. -/
theorem GluesHom.costructuredArrow (hX : Presieve.IsSheaf J (yoneda.obj X)) (hp : p.GluesHom J) :
    (CostructuredArrow.proj E X ⋙ p).GluesHom J := by
  intro a b (g : p.obj a.left ⟶ p.obj b.left) (R : Sieve (p.obj a.left)) hR m hm hmm
  have mcongr : ∀ {c : CostructuredArrow E X} {φ φ' : c ⟶ a} (_ : φ = φ') (h : R (p.map φ.left))
      (h' : R (p.map φ'.left)), m c φ h = m c φ' h' := by
    rintro c φ _ rfl h h'
    rfl
  let A {c : 𝒳} (φ : c ⟶ a.left) : CostructuredArrow.mk (E.map φ ≫ a.hom) ⟶ a :=
    CostructuredArrow.homMk φ
  have hA {c c' : 𝒳} (φ : c ⟶ a.left) (ψ : c' ⟶ c) :
      E.map ψ ≫ E.map φ ≫ a.hom = E.map (ψ ≫ φ) ≫ a.hom := by
    rw [E.map_comp, Category.assoc]
  obtain ⟨n, ⟨hn, hn'⟩, hu⟩ := @hp a.left b.left g R hR (fun c φ h ↦ (m _ (A φ) h).left)
    (fun c φ h ↦ hm _ (A φ) h)
    (fun c c' ψ φ h ↦ congrArg (fun m ↦ m.left) (hmm _ _ (CostructuredArrow.homMk ψ (hA φ ψ) :
      CostructuredArrow.mk (E.map (ψ ≫ φ) ≫ a.hom) ⟶ .mk (E.map φ ≫ a.hom)) (A φ) h))
  have hw : E.map n ≫ b.hom = a.hom := by
    refine (existsUnique_total_glue (a := a.left) hπ hX hR (fun c φ _ ↦ E.map φ ≫ a.hom)
      fun _ _ ψ φ _ ↦ hA φ ψ).unique (fun c φ h ↦ ?_) fun _ _ _ ↦ rfl
    rw [← Category.assoc, ← E.map_comp, hn' c φ h]
    exact CostructuredArrow.w (m _ (A φ) h)
  refine ⟨CostructuredArrow.homMk n hw, ⟨hn, fun c φ h ↦ ?_⟩, fun n' ⟨h, h'⟩ ↦ ?_⟩
  · refine CostructuredArrow.hom_ext _ _ ((hn' c.left φ.left h).trans ?_)
    let ψ : c ⟶ .mk (E.map φ.left ≫ a.hom) := CostructuredArrow.homMk (𝟙 _) (by simp)
    refine (Category.id_comp _).symm.trans (congrArg (fun m ↦ m.left)
      ((hmm _ _ ψ (A φ.left) h).trans (mcongr ?_ _ _)))
    exact CostructuredArrow.hom_ext _ _ (Category.id_comp _)
  · exact CostructuredArrow.hom_ext _ _ (hu _ ⟨h, fun c φ hφ ↦
      congrArg (fun m ↦ m.left) (h' _ (A φ) hφ)⟩)

/-- Objects with a map from their total space to `X` glue, if the objects glue. -/
theorem GluesObj.costructuredArrow (hX : Presieve.IsSheaf J (yoneda.obj X)) (hp : p.GluesObj J) :
    (CostructuredArrow.proj E X ⋙ p).GluesObj J := by
  intro S R hR D hD _
  have e (j : R.arrows.category) : p.obj (D.obj j).left = j.obj.left := congr_obj hD j
  obtain ⟨b, rfl, φ, hφ, hnat⟩ : ∃ (b : 𝒳) (hb : p.obj b = S) (φ : ∀ j, (D.obj j).left ⟶ b),
      (∀ j, p.map (φ j) = eqToHom (e j) ≫ j.obj.hom ≫ eqToHom hb.symm) ∧
        ∀ {i j : R.arrows.category} (u : i ⟶ j), (D.map u).left ≫ φ j = φ i := by
    obtain ⟨b, hb, φ, hφ, -, hnat⟩ := hp R hR (D ⋙ CostructuredArrow.proj E X) hD
      fun _ _ _ ↦ isStronglyCartesian _
    exact ⟨b, hb, φ, hφ, hnat⟩
  have hex {c : 𝒳} (ψ : c ⟶ b) (h : R (p.map ψ)) :
      ∃ (j : R.arrows.category) (l : c ⟶ (D.obj j).left), l ≫ φ j = ψ ∧
        ∀ (j' : R.arrows.category) (l' : c ⟶ (D.obj j').left), l' ≫ φ j' = ψ →
          E.map l ≫ (D.obj j).hom = E.map l' ≫ (D.obj j').hom := by
    let j : R.arrows.category := R.arrows.categoryMk (p.map ψ) h
    obtain ⟨l, ⟨hl, hl'⟩, -⟩ := existsUnique_lift (p := p) (φ j) ψ (eqToHom (e j).symm)
      (by simp [hφ, j])
    refine ⟨j, l, hl', fun j' l' h' ↦ ?_⟩
    let u : j ⟶ j' := ObjectProperty.homMk (Over.homMk (p.map l' ≫ eqToHom (e j')) (by
      have := congrArg p.map h'
      rw [p.map_comp, hφ, eqToHom_refl, Category.comp_id] at this
      exact (Category.assoc _ _ _).trans this))
    have hu : p.map (D.map u).left = eqToHom (e j) ≫ u.hom.left ≫ eqToHom (e j').symm :=
      congr_hom hD u
    have h₁ : l ≫ (D.map u).left = l' := by
      refine hom_ext (p := p) (φ j') ?_ ?_
      · rw [p.map_comp, hl, hu]
        simp [u]
      · rw [Category.assoc, h', hnat, hl']
    rw [← h₁, E.map_comp, Category.assoc, CostructuredArrow.w (D.map u)]
  choose j l hl hx using @hex
  obtain ⟨n, hn, -⟩ := existsUnique_total_glue hπ hX hR
    (fun c ψ h ↦ E.map (l ψ h) ≫ (D.obj (j ψ h)).hom) fun c c' χ ψ h ↦ by
      rw [← Category.assoc, ← E.map_comp]
      exact (hx _ _ _ _ (by rw [Category.assoc, hl])).symm
  have hφR (j : R.arrows.category) : R (p.map (φ j)) := by
    rw [hφ, eqToHom_refl, Category.comp_id]
    exact R.downward_closed j.property _
  refine ⟨.mk n, rfl, fun j ↦ CostructuredArrow.homMk (φ j) ((hn _ _ (hφR j)).trans
    ((hx _ _ j (𝟙 _) (Category.id_comp _)).trans (by simp))), hφ,
    fun _ ↦ isStronglyCartesian _, fun u ↦ CostructuredArrow.hom_ext _ _ (hnat u)⟩

end CategoryTheory.Functor
