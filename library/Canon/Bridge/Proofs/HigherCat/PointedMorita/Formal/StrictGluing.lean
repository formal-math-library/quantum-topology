import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.CoverPullback
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.StrictFamily

/-!
# Exact gluing of families

The families of a weak calculus of squares glue exactly along covers, so they form a calculus of
squares.  Chains and arrows go to their families of restrictions, compatibly with restrictions and
the tensor product.

## Main definitions

* `HigherCat.PointedMorita.WeakCalculus.squareCalculus`: the calculus of squares of the families.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat.PointedMorita.WeakCalculus

variable {E : WeakCalculus.{u}} {a b c n m : ℕ} {θ : ⦋a⦌ ⟶ ⦋n⦌} {φ : ⦋b⦌ ⟶ ⦋n⦌} {γ : ⦋c⦌ ⟶ ⦋a⦌}
  {δ : ⦋c⦌ ⟶ ⦋b⦌}

/-- Families which agree on the common face of a cover have a common extension. -/
theorem Family.exists_glue (hC : IsCover θ φ γ δ) (x : Family E a) (y : Family E b)
    (e : x.restrict γ = y.restrict δ) :
    ∃ z : Family E n, z.restrict θ = x ∧ z.restrict φ = y := by
  have ept : x.pt γ = y.pt δ := by
    simpa [Family.restrict] using congrArg (fun k : Family E c => k.pt (𝟙 ⦋c⦌)) e
  have ecmp : ∀ {l : ℕ} (ν : ⦋l⦌ ⟶ ⦋c⦌), x.cmp ν γ = y.cmp ν δ := fun ν => by
    simpa [Family.restrict] using congrArg (fun k : Family E c => k.cmp ν (𝟙 ⦋c⦌)) e
  have hpq : E.tgt (x.cmp γ (𝟙 _)) = E.src (E.symmPath (y.isPath_cmp δ (𝟙 _))) := by
    rw [x.tgt_cmp, src_symmPath, y.tgt_cmp, Category.comp_id, Category.comp_id, ept]
  obtain ⟨z, i, j, hi, hj, hiz, hix, hjz, hjy, h, hij⟩ := E.exists_glue hC (x.pt (𝟙 _))
    (y.pt (𝟙 _)) _ (E.isPath_comp hpq (x.isPath_cmp _ _) (isPath_symmPath _))
    (by rw [E.src_comp, x.src_cmp]) (by rw [E.tgt_comp, tgt_symmPath, y.src_cmp])
  have hI : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌), E.tgt (E.resM f i) = E.src (x.cmp f (𝟙 _)) := fun f => by
    rw [E.tgt_resM, hix, x.src_cmp]
  have hJ : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋b⦌), E.tgt (E.resM g j) = E.src (y.cmp g (𝟙 _)) := fun g => by
    rw [E.tgt_resM, hjy, y.src_cmp]
  let A {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌) : E.Mor l := E.comp (E.resM f i) (x.cmp f (𝟙 _)) (hI f)
  let B {l : ℕ} (g : ⦋l⦌ ⟶ ⦋b⦌) : E.Mor l := E.comp (E.resM g j) (y.cmp g (𝟙 _)) (hJ g)
  have hA : ∀ {k l : ℕ} (ψ : ⦋k⦌ ⟶ ⦋l⦌) (f : ⦋l⦌ ⟶ ⦋a⦌)
      (h : E.tgt (E.resM ψ (A f)) = E.src (x.cmp ψ f)),
      E.comp (E.resM ψ (A f)) (x.cmp ψ f) h = A (ψ ≫ f) := fun ψ f h => by
    have hx := x.cmp_comp ψ f (𝟙 _)
    simp only [Category.comp_id] at hx
    rw [E.comp_congr (E.resM_comp _ _ _ _) rfl, E.assoc _ _ _ _
      (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])]
    exact E.comp_congr (E.resM_resM _ _ _) hx _
  have hB : ∀ {k l : ℕ} (ψ : ⦋k⦌ ⟶ ⦋l⦌) (g : ⦋l⦌ ⟶ ⦋b⦌)
      (h : E.tgt (E.resM ψ (B g)) = E.src (y.cmp ψ g)),
      E.comp (E.resM ψ (B g)) (y.cmp ψ g) h = B (ψ ≫ g) := fun ψ g h => by
    have hy := y.cmp_comp ψ g (𝟙 _)
    simp only [Category.comp_id] at hy
    rw [E.comp_congr (E.resM_comp _ _ _ _) rfl, E.assoc _ _ _ _
      (by rw [E.tgt_resM, y.tgt_cmp, y.src_cmp, Category.comp_id])]
    exact E.comp_congr (E.resM_resM _ _ _) hy _
  have hAB₀ : A γ = B δ := by
    change E.comp (E.resM γ i) _ _ = E.comp (E.resM δ j) _ _
    rw [E.comp_congr hij.symm rfl, E.assoc _ _ _ h (by rw [E.tgt_comp, tgt_symmPath])]
    refine E.comp_congr rfl ?_ _
    rw [E.assoc _ _ _ hpq (tgt_symmPath _), E.comp_congr rfl (symmPath_comp _ _), E.comp_one']
  have hAB : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌) (g : ⦋l⦌ ⟶ ⦋b⦌), f ≫ θ = g ≫ φ → A f = B g := by
    intro l f g efg
    obtain ⟨ν, rfl, rfl⟩ := hC.exists_comp_eq f g efg
    have k₁ : E.tgt (E.resM ν (A γ)) = E.src (x.cmp ν γ) := by
      rw [E.tgt_resM, E.tgt_comp, x.tgt_cmp, x.src_cmp, Category.comp_id]
    have k₂ : E.tgt (E.resM ν (B δ)) = E.src (y.cmp ν δ) := by
      rw [E.tgt_resM, E.tgt_comp, y.tgt_cmp, y.src_cmp, Category.comp_id]
    rw [← hA ν γ k₁, ← hB ν δ k₂]
    exact E.comp_congr (congrArg _ hAB₀) (ecmp ν) _
  have hAp : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌), E.IsPath (A f) := fun f =>
    E.isPath_comp _ (E.isPath_resM f hi) (x.isPath_cmp _ _)
  have hBp : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋b⦌), E.IsPath (B g) := fun g =>
    E.isPath_comp _ (E.isPath_resM g hj) (y.isPath_cmp _ _)
  have hAs : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌), E.src (A f) = E.res (f ≫ θ) z := fun f => by
    rw [E.src_comp, E.src_resM, hiz, E.res_res]
  have hBs : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋b⦌), E.src (B g) = E.res (g ≫ φ) z := fun g => by
    rw [E.src_comp, E.src_resM, hjz, E.res_res]
  have hex : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), ∃ u : E.Mor l, E.IsPath u ∧ E.src u = E.res ω z ∧
      (∀ f, f ≫ θ = ω → u = A f) ∧ ∀ g, g ≫ φ = ω → u = B g := fun {l} ω => by
    by_cases h₁ : ∃ f, f ≫ θ = ω
    · obtain ⟨f, rfl⟩ := h₁
      exact ⟨A f, hAp f, hAs f, fun f' e' => congrArg A (hC.eq_of_comp_left e'.symm),
        fun g e' => hAB f g e'.symm⟩
    by_cases h₂ : ∃ g, g ≫ φ = ω
    · obtain ⟨g, rfl⟩ := h₂
      exact ⟨B g, hBp g, hBs g, fun f e' => (h₁ ⟨f, e'⟩).elim,
        fun g' e' => congrArg B (hC.eq_of_comp_right e'.symm)⟩
    exact ⟨E.one (E.res ω z), E.isPath_one _, E.src_one _, fun f e' => (h₁ ⟨f, e'⟩).elim,
      fun g e' => (h₂ ⟨g, e'⟩).elim⟩
  let u {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌) : E.Mor l := (hex ω).choose
  have hu : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), E.IsPath (u ω) := fun ω => (hex ω).choose_spec.1
  have huz : ∀ {l : ℕ} (ω : ⦋l⦌ ⟶ ⦋n⦌), E.src (u ω) = E.res ω z := fun ω =>
    (hex ω).choose_spec.2.1
  have huA : ∀ {l : ℕ} (f : ⦋l⦌ ⟶ ⦋a⦌), u (f ≫ θ) = A f := fun f =>
    (hex _).choose_spec.2.2.1 f rfl
  have huB : ∀ {l : ℕ} (g : ⦋l⦌ ⟶ ⦋b⦌), u (g ≫ φ) = B g := fun g =>
    (hex _).choose_spec.2.2.2 g rfl
  refine ⟨Family.ofPaths z u hu huz, ?_, ?_⟩
  · refine Family.ext (funext fun l => funext fun f => ?_)
      (funext fun k => funext fun l => funext fun ψ => funext fun f => ?_)
    · change E.tgt (u (f ≫ θ)) = x.pt f
      rw [huA, E.tgt_comp, x.tgt_cmp, Category.comp_id]
    · have k : E.tgt (E.resM ψ (u (f ≫ θ))) = E.src (x.cmp ψ f) := by
        rw [huA, E.tgt_resM, E.tgt_comp, x.tgt_cmp, x.src_cmp, Category.comp_id]
      refine Family.eq_ofPaths_cmp z u hu huz ψ (f ≫ θ) k ?_
      rw [E.comp_congr (congrArg _ (huA f)) rfl, hA, ← Category.assoc, huA]
  · refine Family.ext (funext fun l => funext fun g => ?_)
      (funext fun k => funext fun l => funext fun ψ => funext fun g => ?_)
    · change E.tgt (u (g ≫ φ)) = y.pt g
      rw [huB, E.tgt_comp, y.tgt_cmp, Category.comp_id]
    · have k : E.tgt (E.resM ψ (u (g ≫ φ))) = E.src (y.cmp ψ g) := by
        rw [huB, E.tgt_resM, E.tgt_comp, y.tgt_cmp, y.src_cmp, Category.comp_id]
      refine Family.eq_ofPaths_cmp z u hu huz ψ (g ≫ φ) k ?_
      rw [E.comp_congr (congrArg _ (huB g)) rfl, hB, ← Category.assoc, huB]

/-- Arrows between the faces of two families which agree on the common face are the faces of an
arrow. -/
theorem FamilyHom.exists_lift (hC : IsCover θ φ γ δ) (x y : Family E n) (f : FamilyHom E a)
    (g : FamilyHom E b) (hfs : f.dom = x.restrict θ) (hft : f.cod = y.restrict θ)
    (hgs : g.dom = x.restrict φ) (hgt : g.cod = y.restrict φ)
    (e : f.restrict γ = g.restrict δ) :
    ∃ w : FamilyHom E n, w.dom = x ∧ w.cod = y ∧ w.restrict θ = f ∧ w.restrict φ = g := by
  have efg : f.app γ = g.app δ := by
    simpa [FamilyHom.restrict] using congrArg (fun k : FamilyHom E c => k.app (𝟙 ⦋c⦌)) e
  have key : ∀ {a' : ℕ} (ρ : ⦋a'⦌ ⟶ ⦋n⦌) (k : FamilyHom E a') (hs : k.dom = x.restrict ρ)
      (ht : k.cod = y.restrict ρ), ∃ k₀ : E.Mor a', E.src k₀ = E.res ρ (x.pt (𝟙 _)) ∧
      E.tgt k₀ = E.res ρ (y.pt (𝟙 _)) ∧
      E.Commutes (x.cmp ρ (𝟙 _)) (k.app (𝟙 _)) k₀ (y.cmp ρ (𝟙 _)) := fun ρ k hs ht => by
    obtain ⟨k₀, h₁, h₂, hk⟩ := exists_commutes (p := x.cmp ρ (𝟙 _)) (a := k.app (𝟙 _))
      (y.isPath_cmp ρ (𝟙 _)) (by rw [x.tgt_cmp, k.src_app, hs]; simp [Family.restrict])
      (by rw [k.tgt_app, ht, y.tgt_cmp]; simp [Family.restrict])
    exact ⟨k₀, h₁.trans (x.src_cmp _ _), h₂.trans (y.src_cmp _ _), hk⟩
  obtain ⟨f₀, hf₁, hf₂, hf₃⟩ := key θ f hfs hft
  obtain ⟨g₀, hg₁, hg₂, hg₃⟩ := key φ g hgs hgt
  have side : ∀ {a' l : ℕ} (ρ : ⦋a'⦌ ⟶ ⦋n⦌) (σ : ⦋l⦌ ⟶ ⦋a'⦌) (k : FamilyHom E a')
      (k₀ : E.Mor a'), k.dom = x.restrict ρ → k.cod = y.restrict ρ →
      E.Commutes (x.cmp ρ (𝟙 _)) (k.app (𝟙 _)) k₀ (y.cmp ρ (𝟙 _)) →
      E.Commutes (x.cmp (σ ≫ ρ) (𝟙 _)) (k.app σ) (E.resM σ k₀) (y.cmp (σ ≫ ρ) (𝟙 _)) :=
    fun ρ σ k k₀ hs ht hk => by
      have hn := k.commutes_app σ
      simp only [hs, ht, Family.restrict, Category.id_comp] at hn
      have hx := x.cmp_comp σ ρ (𝟙 _)
      have hy := y.cmp_comp σ ρ (𝟙 _)
      simp only [Category.comp_id] at hx hy
      have hp := (hk.resM σ).paste hn
        (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
        (by rw [E.tgt_resM, y.tgt_cmp, y.src_cmp, Category.comp_id])
      rwa [hx, hy] at hp
  have e₀ : E.resM γ f₀ = E.resM δ g₀ := by
    have s₁ := side θ γ f f₀ hfs hft hf₃
    have s₂ := side φ δ g g₀ hgs hgt hg₃
    rw [← efg, ← hC.comp_eq] at s₂
    exact commutes_unique_left (y.isPath_cmp _ _) s₁ s₂
  obtain ⟨w₀, hw₁, hw₂, hw₃, hw₄⟩ := E.exists_lift hC _ _ f₀ g₀ hf₁ hf₂ hg₁ hg₂ e₀
  obtain ⟨w, rfl, rfl, rfl⟩ := FamilyHom.exists_of_app_id x y w₀ hw₁ hw₂
  refine ⟨w, rfl, rfl, FamilyHom.ext_id hfs.symm hft.symm ?_,
    FamilyHom.ext_id hgs.symm hgt.symm ?_⟩
  · change w.app (𝟙 _ ≫ θ) = _
    rw [Category.id_comp]
    exact commutes_unique_right (w.dom.isPath_cmp _ _) (hw₃ ▸ w.commutes_app θ) hf₃
  · change w.app (𝟙 _ ≫ φ) = _
    rw [Category.id_comp]
    exact commutes_unique_right (w.dom.isPath_cmp _ _) (hw₄ ▸ w.commutes_app φ) hg₃

/-- A natural family with invertible faces is invertible. -/
theorem FamilyHom.isIso_of_cover (hC : IsCover θ φ γ δ) (w : FamilyHom E n)
    (h₁ : E.families.IsIso (w.restrict θ)) (h₂ : E.families.IsIso (w.restrict φ)) :
    E.families.IsIso w := by
  rw [families_isIso_iff] at h₁ h₂ ⊢
  simp only [FamilyHom.restrict, Category.id_comp] at h₁ h₂
  exact E.isIso_of_cover hC _
    ((isIso_iff_of_commutes (w.dom.isPath_cmp _ _) (w.cod.isPath_cmp _ _) (w.commutes_app θ)).1 h₁)
    ((isIso_iff_of_commutes (w.dom.isPath_cmp _ _) (w.cod.isPath_cmp _ _) (w.commutes_app φ)).1 h₂)

/-- Endomorphisms of a degenerate edge with identity first sides and the second side of the first
invertible: the first is invertible when the composite is. -/
theorem FamilyHom.isIso_of_globular (x : Family E 0) (f g : FamilyHom E 1) (h : f.cod = g.dom)
    (hfs : f.dom = x.restrict (vtx ![0, 0])) (hft : f.cod = x.restrict (vtx ![0, 0]))
    (hgt : g.cod = x.restrict (vtx ![0, 0]))
    (hf₀ : f.restrict (vtx ![0]) = FamilyHom.id x) (hg₀ : g.restrict (vtx ![0]) = FamilyHom.id x)
    (hf₁ : E.families.IsIso (f.restrict (vtx ![1])))
    (hfg : E.families.IsIso (f.comp g h)) : E.families.IsIso f := by
  rw [families_isIso_iff] at hfg hf₁ ⊢
  have hp := x.isPath_cmp (vtx ![0, 0]) (𝟙 ⦋0⦌)
  have conj : ∀ k : FamilyHom E 1, k.dom = x.restrict (vtx ![0, 0]) →
      k.cod = x.restrict (vtx ![0, 0]) → k.restrict (vtx ![0]) = FamilyHom.id x →
      ∃ k₀ : E.Mor 1, E.src k₀ = E.res (vtx ![0, 0]) (x.pt (𝟙 _)) ∧
        E.tgt k₀ = E.res (vtx ![0, 0]) (x.pt (𝟙 _)) ∧
        E.resM (vtx ![0]) k₀ = E.one (x.pt (𝟙 _)) ∧
        E.resM (vtx ![1]) k₀ = k.app (vtx ![1]) ∧
        E.Commutes (x.cmp (vtx ![0, 0]) (𝟙 _)) (k.app (𝟙 _)) k₀
          (x.cmp (vtx ![0, 0]) (𝟙 _)) := fun k hs ht hk₀ => by
    obtain ⟨k₀, hs₀, ht₀, hk⟩ := exists_commutes (p := x.cmp (vtx ![0, 0]) (𝟙 _))
      (a := k.app (𝟙 _)) hp (by rw [x.tgt_cmp, k.src_app, hs]; simp [Family.restrict])
      (by rw [k.tgt_app, ht, x.tgt_cmp]; simp [Family.restrict])
    have hv : ∀ v : ⦋0⦌ ⟶ ⦋1⦌, E.resM v k₀ = k.app v := fun v => by
      have hv0 : v ≫ vtx ![0, 0] = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
      have hn := k.commutes_app v
      simp only [hs, ht, Family.restrict, Category.id_comp] at hn
      have hx := x.cmp_comp v (vtx ![0, 0]) (𝟙 _)
      simp only [Category.comp_id, hv0, x.cmp_id] at hx
      have hq := (hk.resM v).paste hn
        (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
        (by rw [E.tgt_resM, x.tgt_cmp, x.src_cmp, Category.comp_id])
      rw [hx] at hq
      exact commutes_unique_left (E.isPath_one _) hq (SquareData.commutes_one
        (by rw [k.src_app, hs]; exact congrArg x.pt hv0)
        (by rw [k.tgt_app, ht]; exact congrArg x.pt hv0))
    have ev : k.app (vtx ![0]) = E.one (x.pt (𝟙 _)) := by
      simpa [FamilyHom.restrict, FamilyHom.id] using
        congrArg (fun w : FamilyHom E 0 => w.app (𝟙 ⦋0⦌)) hk₀
    exact ⟨k₀, hs₀.trans (x.src_cmp _ _), ht₀.trans (x.src_cmp _ _), (hv _).trans ev, hv _, hk⟩
  obtain ⟨f₀, hf₂, hf₃, hf₄, hf₅, hfc⟩ := conj f hfs hft hf₀
  obtain ⟨g₀, hg₂, hg₃, hg₄, -, hgc⟩ := conj g (h.symm.trans hft) hgt hg₀
  have hfg₀ := hfc.comp hgc (by rw [f.tgt_app, g.src_app, h]) (hf₃.trans hg₂.symm)
  simp only [FamilyHom.restrict, Category.id_comp] at hf₁
  exact (isIso_iff_of_commutes hp hp hfc).2 (E.isIso_of_globular (x.pt (𝟙 _)) f₀ g₀ _ hf₂ hf₃
    hg₃ hf₄ hg₄ (hf₅ ▸ hf₁) ((isIso_iff_of_commutes hp hp hfg₀).1 hfg))

variable (E)

/-- The calculus of squares of the families. -/
def squareCalculus : SquareCalculus.{u} where
  toSquareData := E.families
  exists_glue hC x y e := Family.exists_glue hC x y e
  exists_lift hC x y f g h₁ h₂ h₃ h₄ e := FamilyHom.exists_lift hC x y f g h₁ h₂ h₃ h₄ e
  isIso_of_cover hC w h₁ h₂ := FamilyHom.isIso_of_cover hC w h₁ h₂
  isIso_of_globular x f g h h₁ h₂ h₃ h₄ h₅ h₆ hfg :=
    FamilyHom.isIso_of_globular x f g h h₁ h₂ h₃ h₄ h₅ h₆ hfg

variable {E}

/-- The restriction of the family of a chain is the family of its restriction. -/
theorem Family.restrict_of (ρ : ⦋m⦌ ⟶ ⦋n⦌) (x : E.Ob n) :
    (Family.of x).restrict ρ = Family.of (E.res ρ x) := by
  ext <;> simp [Family.restrict, Family.of, E.res_res]

/-- The tensor product of the families of two chains is the family of their tensor product. -/
theorem Family.tensor_of (x y : E.Ob n) :
    (Family.of x).tensor (Family.of y) = Family.of (E.ten x y) := by
  ext <;> simp [Family.tensor, Family.of, E.res_ten, E.tenM_one]

/-- The restriction of the natural family of an arrow is that of its restriction. -/
theorem FamilyHom.restrict_of (ρ : ⦋m⦌ ⟶ ⦋n⦌) (f : E.Mor n) :
    (FamilyHom.of f).restrict ρ = FamilyHom.of (E.resM ρ f) :=
  FamilyHom.ext_id ((Family.restrict_of ρ _).trans (congrArg Family.of (E.src_resM ρ f).symm))
    ((Family.restrict_of ρ _).trans (congrArg Family.of (E.tgt_resM ρ f).symm))
    (by simp [FamilyHom.restrict, FamilyHom.of, E.resM_id])

/-- The natural family of an identity is an identity. -/
theorem FamilyHom.of_one (x : E.Ob n) : FamilyHom.of (E.one x) = FamilyHom.id (Family.of x) :=
  FamilyHom.ext_id (congrArg Family.of (E.src_one x)) (congrArg Family.of (E.tgt_one x))
    (by simp [FamilyHom.of, FamilyHom.id, Family.of, E.resM_one])

/-- The natural family of a composite is the composite. -/
theorem FamilyHom.of_comp (f g : E.Mor n) (h : E.tgt f = E.src g) :
    FamilyHom.of (E.comp f g h) =
      (FamilyHom.of f).comp (FamilyHom.of g) (congrArg Family.of h) :=
  FamilyHom.ext_id (congrArg Family.of (E.src_comp f g h)) (congrArg Family.of (E.tgt_comp f g h))
    (by simp [FamilyHom.of, FamilyHom.comp, E.resM_comp])

/-- The natural family of a tensor product is the tensor product. -/
theorem FamilyHom.tensor_of (f g : E.Mor n) :
    (FamilyHom.of f).tensor (FamilyHom.of g) = FamilyHom.of (E.tenM f g) :=
  FamilyHom.ext_id ((Family.tensor_of _ _).trans (congrArg Family.of (E.src_tenM f g).symm))
    ((Family.tensor_of _ _).trans (congrArg Family.of (E.tgt_tenM f g).symm))
    (by simp [FamilyHom.tensor, FamilyHom.of, E.resM_id])

end HigherCat.PointedMorita.WeakCalculus
