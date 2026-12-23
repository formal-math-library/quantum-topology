import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.ClassComponents

/-!
# From a tower of resolutions to the functorial resolutions

Let `E` be a tower of semifree algebras under the resolution of `D` with compatible surjections of
acyclic kernel to a tower `C` under `D`. The resolutions `G` of the `E` map to the `E` and to the
resolutions of the `C`, strictly and under the resolution of the resolution of `D`, and both maps
are over `C`. So if the colimit of the mapping spaces out of `E` with given classes maps to that
out of the resolution of `D` by a weak equivalence, so does that out of the resolutions of `C`.

## Main definitions and results

* `DerivedGeometry.resolve`, `DerivedGeometry.resolveProj`: the resolution as a functor.
* `CommDGAlgCat.towerMapsMap`: a map of towers over a map of their bases, on mapping spaces.
* `ReducedPoints.isWeakEquivalence_desc_resolve`: the comparison.
-/

universe u

open CategoryTheory Limits Opposite Simplicial DirectSum DerivedGeometry CommDGAlgCat

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {X Y Z : CommDGAlgCat.{u} k} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- Surjections with acyclic kernels compose. -/
theorem exists_kernel_primitive_comp (hf : Function.Surjective f.hom.toAlgHom)
    (hfker : ∀ a, f.hom.toAlgHom a = 0 → X.obj.d a = 0 →
      ∃ c, f.hom.toAlgHom c = 0 ∧ X.obj.d c = a)
    (hgker : ∀ a, g.hom.toAlgHom a = 0 → Y.obj.d a = 0 →
      ∃ c, g.hom.toAlgHom c = 0 ∧ Y.obj.d c = a)
    (a : X.obj.carrier) (ha : (f ≫ g).hom.toAlgHom a = 0) (hda : X.obj.d a = 0) :
    ∃ c, (f ≫ g).hom.toAlgHom c = 0 ∧ X.obj.d c = a := by
  obtain ⟨w, hw, hdw⟩ := hgker (f.hom.toAlgHom a) ha
    ((f.hom.map_d a).symm.trans ((congrArg _ hda).trans (map_zero _)))
  obtain ⟨w', rfl⟩ := hf w
  obtain ⟨c, hc, hdc⟩ := hfker (a - X.obj.d w')
    (by rw [map_sub, f.hom.map_d, hdw, sub_self]) (by rw [map_sub, hda, X.obj.d_d, sub_zero])
  refine ⟨w' + c, ?_, by rw [map_add, hdc]; abel⟩
  show g.hom.toAlgHom (f.hom.toAlgHom (w' + c)) = 0
  rw [map_add, hc, add_zero, hw]

end CommDGAlgCat

namespace DerivedGeometry

variable (k : Type u) [CommRing k] [Algebra ℚ k]

/-- The semifree resolution as a functor of dg algebras. -/
noncomputable def resolve : CommDGAlgCat.{u} k ⥤ CommDGAlgCat.{u} k where
  obj := semifreeResolution
  map := resolutionMap
  map_id := resolutionMap_id
  map_comp := resolutionMap_comp

/-- The maps from the resolutions. -/
noncomputable def resolveProj : resolve k ⟶ 𝟭 (CommDGAlgCat.{u} k) where
  app := resolutionProj
  naturality _ _ f := resolutionMap_proj f

variable {k} {X Y A S : CommDGAlgCat.{u} k}

/-- Composition with a map between resolutions of one algebra, over it, is a homotopy
equivalence of mapping spaces. -/
theorem isHomotopyEquivalence_mapsPrecomp_of_over {q : X ⟶ A} {q' : Y ⟶ A} (hX : IsSemifree X)
    (hY : IsSemifree Y) (hS : IsSemifree S) (hsurj : Function.Surjective q.hom.toAlgHom)
    (hker : ∀ a, q.hom.toAlgHom a = 0 → X.obj.d a = 0 →
      ∃ c, q.hom.toAlgHom c = 0 ∧ X.obj.d c = a)
    (hsurj' : Function.Surjective q'.hom.toAlgHom)
    (hker' : ∀ a, q'.hom.toAlgHom a = 0 → Y.obj.d a = 0 →
      ∃ c, q'.hom.toAlgHom c = 0 ∧ Y.obj.d c = a)
    {f : X ⟶ Y} (hf : f ≫ q' = q) :
    InfinityCat.IsHomotopyEquivalence (mapsPrecomp S f) := by
  let X' : (semifreeAlgebras k).Obj := ⟨X, hX⟩
  let Y' : (semifreeAlgebras k).Obj := ⟨Y, hY⟩
  let S' : (semifreeAlgebras k).Obj := ⟨S, hS⟩
  have e : mapsPrecomp S f =
      CoherentNerve.sPrecomp (homOfMap (X := X') (Y := Y') f) S' := by
    ext d φ
    exact (congrArg (mapsUnderFormsEquiv X S d).symm
      (mapsUnderFormsEquiv_sPrecomp (X := X') (Y := Y') (R := S') f d φ).symm).trans
        (Equiv.symm_apply_apply _ _)
  rw [e]
  exact isHomotopyEquivalence_sPrecomp_of_over (X := X') (Y := Y') hsurj hker hsurj' hker' hf S'

end DerivedGeometry

namespace CommDGAlgCat

variable {k : Type u} [CommRing k] {A₁ A₂ S : CommDGAlgCat.{u} k}
  {E₁ E₂ : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k} {b₁ : (Functor.const ℕᵒᵖ).obj A₁ ⟶ E₁}
  {b₂ : (Functor.const ℕᵒᵖ).obj A₂ ⟶ E₂} {f : A₁ ⟶ A₂} {η : E₁ ⟶ E₂}
  (hη : ∀ j, b₁.app j ≫ η.app j = f ≫ b₂.app j)
  {C₁ : (mapsUnderForms A₁ S : SSet.{u}).Subcomplex}
  {C₂ : (mapsUnderForms A₂ S : SSet.{u}).Subcomplex} (hC : C₁.preimage (mapsPrecomp S f) = C₂)

include hη hC in
/-- The two simplicial subsets of maps out of a stage correspond. -/
theorem preimage_towerMaps (j : ℕ) :
    (C₁.preimage (mapsPrecomp S (b₁.app (op j)))).preimage (mapsPrecomp S (η.app (op j))) =
      C₂.preimage (mapsPrecomp S (b₂.app (op j))) := by
  subst hC
  refine Subfunctor.ext (funext fun d => Set.ext fun φ => ?_)
  show (mapsPrecomp S (b₁.app (op j))).app d ((mapsPrecomp S (η.app (op j))).app d φ) ∈ C₁.obj d ↔
    (mapsPrecomp S f).app d ((mapsPrecomp S (b₂.app (op j))).app d φ) ∈ C₁.obj d
  rw [mapsPrecomp_comp_apply S _ _ (hη (op j)), mapsPrecomp_comp_apply S _ _ rfl]

/-- A map of towers over a map of their bases, on mapping spaces. -/
noncomputable def towerMapsMap : towerMaps b₂ C₂ ⟶ towerMaps b₁ C₁ where
  app j := SSet.Subcomplex.lift ((C₂.preimage _).ι ≫ mapsPrecomp S (η.app (op j))) (by
    rintro d _ ⟨φ, rfl⟩
    exact le_of_eq (preimage_towerMaps hη hC j).symm d φ.2)
  naturality i j g := by
    ext d φ
    refine Subtype.ext ?_
    show (mapsPrecomp S (η.app (op j))).app d ((mapsPrecomp S (E₂.map g.op)).app d φ.1) =
      (mapsPrecomp S (E₁.map g.op)).app d ((mapsPrecomp S (η.app (op i))).app d φ.1)
    rw [mapsPrecomp_comp_apply S _ _ rfl, mapsPrecomp_comp_apply S _ _ rfl, η.naturality]

/-- The map of the bases, on mapping spaces. -/
noncomputable def componentsMap : (C₂ : SSet.{u}) ⟶ C₁ :=
  SSet.Subcomplex.lift (C₂.ι ≫ mapsPrecomp S f) (by
    rintro d _ ⟨φ, rfl⟩
    exact le_of_eq hC.symm d φ.2)

/-- The map of towers commutes with the restrictions to the bases. -/
theorem towerMapsMap_cocone (j : ℕ) :
    (towerMapsMap hη hC).app j ≫ (towerMapsCocone b₁ C₁).ι.app j =
      (towerMapsCocone b₂ C₂).ι.app j ≫ componentsMap hC := by
  ext d φ
  refine Subtype.ext ?_
  show (mapsPrecomp S (b₁.app (op j))).app d ((mapsPrecomp S (η.app (op j))).app d φ.1) =
    (mapsPrecomp S f).app d ((mapsPrecomp S (b₂.app (op j))).app d φ.1)
  rw [mapsPrecomp_comp_apply S _ _ (hη (op j)), mapsPrecomp_comp_apply S _ _ rfl]

/-- A homotopy equivalence restricts to the maps into a union of components. -/
theorem isWeakEquivalence_lift_of_preimage_eq {X Y : SSet.{u}} {g : X ⟶ Y}
    (hg : InfinityCat.IsHomotopyEquivalence g) {D : Y.Subcomplex} (hD : D.IsComponentwise)
    {D' : X.Subcomplex} (h : D.preimage g = D') (l : (D' : SSet.{u}) ⟶ D)
    (hl : l ≫ D.ι = D'.ι ≫ g) : HigherCat.IsWeakEquivalence l := by
  subst h
  have e : l = SSet.Subcomplex.lift ((D.preimage g).ι ≫ g)
      (by rintro d _ ⟨x, rfl⟩; exact x.2) := (cancel_mono D.ι).1 hl
  rw [e]
  exact (hg.restrict hD).isWeakEquivalence

include hη hC in
/-- A stagewise equivalence of towers over an equivalence of bases: one colimit maps to its base by
a weak equivalence if and only if the other does. -/
theorem isWeakEquivalence_desc_iff (hC₁ : C₁.IsComponentwise)
    (hf : InfinityCat.IsHomotopyEquivalence (mapsPrecomp S f))
    (hj : ∀ j : ℕ, InfinityCat.IsHomotopyEquivalence (mapsPrecomp S (η.app (op j)))) :
    HigherCat.IsWeakEquivalence (colimit.desc (towerMaps b₂ C₂) (towerMapsCocone b₂ C₂)) ↔
      HigherCat.IsWeakEquivalence (colimit.desc (towerMaps b₁ C₁) (towerMapsCocone b₁ C₁)) := by
  let m : colimit (towerMaps b₂ C₂) ⟶ colimit (towerMaps b₁ C₁) := colimMap (towerMapsMap hη hC)
  have hm : HigherCat.IsWeakEquivalence m :=
    CobordismProgram.isWeakEquivalence_of_isColimit (towerMapsMap hη hC)
      (fun j => isWeakEquivalence_lift_of_preimage_eq (hj j) (hC₁.preimage _)
        (preimage_towerMaps hη hC j) _ rfl)
      (colimit.isColimit _) (colimit.isColimit _) m fun j => ι_colimMap _ j
  have hF : HigherCat.IsWeakEquivalence (componentsMap hC) :=
    isWeakEquivalence_lift_of_preimage_eq hf hC₁ hC _ rfl
  have e : m ≫ colimit.desc (towerMaps b₁ C₁) (towerMapsCocone b₁ C₁) =
      colimit.desc (towerMaps b₂ C₂) (towerMapsCocone b₂ C₂) ≫ componentsMap hC :=
    colimit.hom_ext fun j => by
      rw [ι_colimMap_assoc, colimit.ι_desc]
      erw [colimit.ι_desc_assoc]
      exact towerMapsMap_cocone hη hC j
  exact ⟨fun h => hm.of_comp_left (e ▸ h.comp hF),
    fun h => hF.of_comp_right (e ▸ hm.comp h)⟩

end CommDGAlgCat

namespace ReducedPoints

variable {k : Type u} [CommRing k] [Algebra ℚ k] {S D : CommDGAlgCat.{u} k} {A : Type u}
  [CommRing A] [Algebra k A]

omit [Algebra ℚ k] in
/-- A map over `q'` from an algebra whose map `q` is surjective is surjective on classes. -/
theorem exists_class_eq {X Y : CommDGAlgCat.{u} k} {q : X ⟶ D} {q' : Y ⟶ D}
    (hX : IsSemifree X) (hq : Function.Surjective q.hom.toAlgHom)
    (hker' : ∀ a, q'.hom.toAlgHom a = 0 → Y.obj.d a = 0 →
      ∃ c, q'.hom.toAlgHom c = 0 ∧ Y.obj.d c = a)
    {f : X ⟶ Y} (hf : f ≫ q' = q) (z : zeroCycles Y) :
    ∃ w, zeroCyclesMap f w - z ∈ zeroBoundaries Y := by
  obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree hX
  obtain ⟨a, ha⟩ := hq (q'.hom.toAlgHom z.1)
  let a₀ : X.obj.carrier := (decompose X.obj.deg a 0).1
  have hda : X.obj.d a₀ = 0 :=
    G.eq_zero_of_neg (by norm_num : (0 : ℤ) - 1 < 0) (X.obj.d_mem (decompose X.obj.deg a 0).2)
  let w : zeroCycles X := ⟨a₀, (decompose X.obj.deg a 0).2, hda⟩
  refine ⟨w, ?_⟩
  have h₀ : q'.hom.toAlgHom (zeroCyclesMap f w - z).1 = 0 := by
    show q'.hom.toAlgHom (f.hom.toAlgHom a₀ - z.1) = 0
    rw [map_sub, show q'.hom.toAlgHom (f.hom.toAlgHom a₀) = q.hom.toAlgHom a₀ from
      congrArg (fun g : X ⟶ D => g.hom.toAlgHom a₀) hf, map_decompose, ha,
      decompose_of_mem_same _ (q'.hom.map_mem z.2.1), sub_self]
  obtain ⟨c, -, hdc⟩ := hker' _ h₀ (zeroCyclesMap f w - z).2.2
  refine ⟨(decompose Y.obj.deg c 1).1, (decompose Y.obj.deg c 1).2, ?_⟩
  rw [d_decompose, hdc]
  exact decompose_of_mem_same _ (by simpa using (zeroCyclesMap f w - z).2.1)

variable (ρ : ((tensorForms S).obj (op ⦋0⦌)).zeroHomology →ₐ[k] A)

/-- The class on the resolution of `D` given by one on `D`. -/
noncomputable def resolvedClass (χ₀ : zeroCycles D →ₐ[k] A) :
    zeroCycles ((resolve k).obj D) →ₐ[k] A :=
  χ₀.comp (zeroCyclesMap ((resolveProj k).app D))

variable {E C : ℕᵒᵖ ⥤ CommDGAlgCat.{u} k}
  (base : (Functor.const ℕᵒᵖ).obj ((resolve k).obj D) ⟶ E) (pr : E ⟶ C)
  (p : (Functor.const ℕᵒᵖ).obj D ⟶ C)

/-- The resolutions of a tower under `D`, under the resolution of `D`. -/
noncomputable def resolveBase :
    (Functor.const ℕᵒᵖ).obj ((resolve k).obj D) ⟶ C ⋙ resolve k where
  app j := (resolve k).map (p.app j)
  naturality i j g := by
    show 𝟙 _ ≫ (resolve k).map (p.app j) = (resolve k).map (p.app i) ≫ (resolve k).map (C.map g)
    rw [Category.id_comp, ← Functor.map_comp]
    exact congrArg (resolve k).map ((Category.id_comp _).symm.trans (p.naturality g))

/-- **Passage to the functorial resolutions.** If the colimit of the maps out of a semifree tower
`E` resolving `C` is weakly equivalent to the maps out of the resolution of `D`, with given
classes, so is that of the maps out of the resolutions of `C`. -/
theorem isWeakEquivalence_desc_resolve
    (hcomm : ∀ j, base.app j ≫ pr.app j = (resolveProj k).app D ≫ p.app j)
    (hS : IsSemifree S) (hD : ∀ i : ℤ, i < 0 → ∀ a ∈ D.obj.deg i, a = 0)
    (hC : ∀ (j : ℕ) (i : ℤ), i < 0 → ∀ a ∈ (C.obj (op j)).obj.deg i, a = 0)
    (hE : ∀ j : ℕ, IsSemifree (E.obj (op j)))
    (hEneg : ∀ (j : ℕ) (i : ℤ), i < 0 → ∀ a ∈ (E.obj (op j)).obj.deg i, a = 0)
    (hsurj : ∀ j : ℕ, Function.Surjective (pr.app (op j)).hom.toAlgHom)
    (hker : ∀ (j : ℕ) a, (pr.app (op j)).hom.toAlgHom a = 0 → (E.obj (op j)).obj.d a = 0 →
      ∃ c, (pr.app (op j)).hom.toAlgHom c = 0 ∧ (E.obj (op j)).obj.d c = a)
    (χ₀ : zeroCycles D →ₐ[k] A) (hχ₀ : ∀ z ∈ zeroBoundaries D, χ₀ z = 0)
    (h : HigherCat.IsWeakEquivalence (colimit.desc _
      (towerMapsCocone base (pointComponents ρ _ (resolvedClass χ₀))))) :
    HigherCat.IsWeakEquivalence (colimit.desc _
      (towerMapsCocone (resolveBase p) (pointComponents ρ _ (resolvedClass χ₀)))) := by
  let Z := (resolve k).obj D
  let a : (resolve k).obj Z ⟶ Z := (resolveProj k).app Z
  let b : (resolve k).obj Z ⟶ Z := (resolve k).map ((resolveProj k).app D)
  let q : (resolve k).obj Z ⟶ D := a ≫ (resolveProj k).app D
  have hb : b ≫ (resolveProj k).app D = q := (resolveProj k).naturality _
  have hZs : Function.Surjective ((resolveProj k).app D).hom.toAlgHom :=
    surjective_resolutionProj D hD
  have hZk := resolutionProj_exists_primitive D
  have hZneg : ∀ i : ℤ, i < 0 → ∀ x ∈ Z.obj.deg i, x = 0 := fun i hi x hx => by
    obtain ⟨G⟩ := FreeGenerators.nonempty_of_isSemifree (isSemifree_semifreeResolution D)
    exact G.eq_zero_of_neg hi hx
  have hqs : Function.Surjective q.hom.toAlgHom :=
    hZs.comp (surjective_resolutionProj Z hZneg)
  have hqk := exists_kernel_primitive_comp a ((resolveProj k).app D)
    (surjective_resolutionProj Z hZneg) (resolutionProj_exists_primitive Z) hZk
  let χ₁ := (resolvedClass χ₀).comp (zeroCyclesMap a)
  have hχ : ∀ z ∈ zeroBoundaries Z, resolvedClass χ₀ z = 0 := fun z hz => by
    obtain ⟨y, hy, e⟩ := hz
    refine hχ₀ _ ⟨((resolveProj k).app D).hom.toAlgHom y,
      ((resolveProj k).app D).hom.map_mem hy, ?_⟩
    exact (((resolveProj k).app D).hom.map_d y).symm.trans (congrArg _ e)
  have hab : χ₁ = (resolvedClass χ₀).comp (zeroCyclesMap b) :=
    AlgHom.ext fun z => congrArg χ₀ (Subtype.ext
      (congrArg (fun g : (resolve k).obj Z ⟶ D => g.hom.toAlgHom z.1) hb.symm))
  have hCa : (pointComponents ρ ((resolve k).obj Z) χ₁).preimage (mapsPrecomp S a) =
      pointComponents ρ Z (resolvedClass χ₀) :=
    preimage_pointComponents ρ a
      (exists_class_eq (isSemifree_semifreeResolution Z) hqs hZk rfl) _ hχ
  have hCb : (pointComponents ρ ((resolve k).obj Z) χ₁).preimage (mapsPrecomp S b) =
      pointComponents ρ Z (resolvedClass χ₀) := by
    rw [hab]
    exact preimage_pointComponents ρ b
      (exists_class_eq (isSemifree_semifreeResolution Z) hqs hZk hb) _ hχ
  have hcw := isComponentwise_pointComponents ρ χ₁
  have hηa : ∀ j, (resolveBase base).app j ≫ (resolveProj k).app (E.obj j) = a ≫ base.app j :=
    fun j => (resolveProj k).naturality (base.app j)
  have hηb : ∀ j, (resolveBase base).app j ≫ (resolve k).map (pr.app j) =
      b ≫ (resolveBase p).app j := fun j => by
    show (resolve k).map (base.app j) ≫ _ = (resolve k).map _ ≫ (resolve k).map (p.app j)
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  have hGs : ∀ j : ℕ, Function.Surjective
      ((resolveProj k).app (E.obj (op j)) ≫ pr.app (op j)).hom.toAlgHom := fun j =>
    (hsurj j).comp (surjective_resolutionProj _ (hEneg j))
  have hGk := fun j : ℕ => exists_kernel_primitive_comp ((resolveProj k).app (E.obj (op j)))
    (pr.app (op j)) (surjective_resolutionProj _ (hEneg j)) (resolutionProj_exists_primitive _)
    (hker j)
  have hA := (isWeakEquivalence_desc_iff (b₁ := resolveBase base) (b₂ := base)
    (η := Functor.whiskerLeft E (resolveProj k)) hηa hCa hcw
    (isHomotopyEquivalence_mapsPrecomp_of_over (isSemifree_semifreeResolution Z)
      (isSemifree_semifreeResolution D) hS hqs hqk hZs hZk rfl)
    (fun j => isHomotopyEquivalence_mapsPrecomp_of_over (isSemifree_semifreeResolution _)
      (hE j) hS (hGs j) (hGk j) (hsurj j) (hker j) rfl)).1 h
  exact (isWeakEquivalence_desc_iff (b₁ := resolveBase base) (b₂ := resolveBase p)
    (η := Functor.whiskerRight pr (resolve k)) hηb hCb hcw
    (isHomotopyEquivalence_mapsPrecomp_of_over (isSemifree_semifreeResolution Z)
      (isSemifree_semifreeResolution D) hS hqs hqk hZs hZk hb)
    (fun j => isHomotopyEquivalence_mapsPrecomp_of_over (isSemifree_semifreeResolution _)
      (isSemifree_semifreeResolution _) hS (hGs j) (hGk j)
      (surjective_resolutionProj _ (hC j)) (resolutionProj_exists_primitive _)
      ((resolveProj k).naturality (pr.app (op j))))).2 hA

end ReducedPoints
