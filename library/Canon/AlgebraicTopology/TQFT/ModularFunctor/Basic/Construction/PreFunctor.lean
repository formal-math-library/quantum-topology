import Canon.AlgebraicTopology.TQFT.ModularFunctor.Basic.Construction.Defs

noncomputable section
open CategoryTheory Geometry Geometry.SimplicialComplex Set Topology TensorProduct
open ExtendedSurface ModularFunctor.LabelSet

namespace DijkgraafWitten

namespace PreFunctor

variable {n : ℕ} [NeZero n]

/-- the chosen representative of the mapping class of an le-morphism -/
def rep {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂) : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface :=
  Quot.out f.toExtendedMorphism.mappingClass

omit [NeZero n] in
lemma res_symm_res {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] (h : Y₁ ≃ₜ Y₂)
    (φ : Coc (ZMod n) Y₁ → ℂ) : res (homC h.symm) (res (homC h) φ) = φ := by
  rw [← res_comp]
  have : (homC h.symm).comp (homC h) = ContinuousMap.id _ :=
    ContinuousMap.ext fun x => h.symm_apply_apply x
  rw [this]
  rfl

omit [NeZero n] in
lemma res_res_symm {Y₁ Y₂ : Type} [TopologicalSpace Y₁] [TopologicalSpace Y₂] (h : Y₁ ≃ₜ Y₂)
    (φ : Coc (ZMod n) Y₂ → ℂ) : res (homC h) (res (homC h.symm) φ) = φ := by
  simpa only [Homeomorph.symm_symm] using res_symm_res h.symm φ

/-- isotopic representatives agree on the boundary and act alike on `V` -/
lemma quot_eq (h2 : IsoInv n) {Y₁ Y₂ : ExtendedSurface} {a b : Homeo Y₁ Y₂}
    (hab : (Quot.mk _ a : MappingClass Y₁ Y₂) = Quot.mk _ b) :
    (∀ i t, a.toHomeomorph (Y₁.param i t) = b.toHomeomorph (Y₁.param i t)) ∧
      ∀ (l : Y₁.boundaryIndex → Lab n), ∀ φ ∈ Vsp n ⟨Y₁, l⟩,
        res (homC a.toHomeomorph) φ = res (homC b.toHomeomorph) φ := by
  have hE := Quot.eqvGen_exact hab
  clear hab
  induction hE with
  | rel x y h => exact h2 _ _ x y h
  | refl => exact ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  | symm x y _ ih => exact ⟨fun i t => (ih.1 i t).symm, fun l φ hφ => (ih.2 l φ hφ).symm⟩
  | trans x y z _ _ ih₁ ih₂ =>
    exact ⟨fun i t => (ih₁.1 i t).trans (ih₂.1 i t),
      fun l φ hφ => (ih₁.2 l φ hφ).trans (ih₂.2 l φ hφ)⟩

lemma rep_mapsLabels (h2 : IsoInv n) {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂) :
    MapsLabels n Y₁ Y₂ (rep f).toHomeomorph := by
  obtain ⟨g, hg, hpl⟩ := f.exists_preservesLabels
  have hA := (quot_eq h2 ((Quot.out_eq _).trans hg.symm)).1
  intro i
  obtain ⟨j, hj, hl⟩ := hpl i
  exact ⟨j, fun t => (hA i t).trans (hj t), hl⟩

variable (n)
variable (h1 : MapMem n) (h2 : IsoInv n) (h3 : VspFinite n)

/-- `V(f) = res h` for the chosen representative `h` of `f` -/
def mapV {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂) : Vsp n Y₁ ≃ₗ[ℂ] Vsp n Y₂ :=
  LinearEquiv.ofLinearMap
    ((res (homC (rep f).toHomeomorph)).restrict (h1 Y₁ Y₂ _ (rep_mapsLabels h2 f)).1)
    ((res (homC (rep f).toHomeomorph.symm)).restrict (h1 Y₁ Y₂ _ (rep_mapsLabels h2 f)).2)
    (LinearMap.ext fun φ => Subtype.ext (res_res_symm _ φ.1))
    (LinearMap.ext fun φ => Subtype.ext (res_symm_res _ φ.1))

lemma mapV_coe {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂) (x : Vsp n Y₁)
    (k : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface)
    (hk : (Quot.mk _ k : MappingClass _ _) = f.toExtendedMorphism.mappingClass) :
    ((mapV n h1 h2 f x : Vsp n Y₂) : Coc (ZMod n) Y₂.toExtendedSurface.carrier → ℂ) =
      res (homC k.toHomeomorph) x.1 :=
  (quot_eq h2 ((Quot.out_eq _).trans hk.symm)).2 Y₁.label x.1 x.2

/-- the pre-modular functor `Y ↦ Vsp n Y`, `f ↦ res f` -/
def preMF : PreModularFunctor (Lab n) where
  space Y := ModuleCat.of ℂ (Vsp n Y)
  finiteDimensional Y := h3 Y
  map f := mapV n h1 h2 f
  map_id f hf := LinearEquiv.ext fun x => Subtype.ext
    (mapV_coe n h1 h2 f x (Homeo.refl _) (by rw [hf]; rfl))
  map_comp f g h hh := LinearEquiv.ext fun x => Subtype.ext
    (mapV_coe n h1 h2 h x ((rep f).trans (rep g)) (by rw [hh]; rfl))

lemma map_coe {Y₁ Y₂ : LES n} (f : Y₁.Hom Y₂) (x : Vsp n Y₁)
    (k : Homeo Y₁.toExtendedSurface Y₂.toExtendedSurface)
    (hk : (Quot.mk _ k : MappingClass _ _) = f.toExtendedMorphism.mappingClass) :
    Subtype.val (p := fun φ => φ ∈ Vsp n Y₂) ((preMF n h1 h2 h3).map f x) =
      res (homC k.toHomeomorph) x.1 :=
  mapV_coe n h1 h2 f x k hk

/-- (2.4) for `preMF`: `V(∅) ≅ ℂ` -/
theorem preMF.emptySurface (h : EmptyDim n) : ∀ Y : LabeledExtendedSurface (Lab n),
    IsEmpty Y.toExtendedSurface.carrier → Module.finrank ℂ ((preMF n h1 h2 h3).space Y) = 1 :=
  h

/-- (2.5) for `preMF`: `V(D, a) ≅ ℂ` if `a = 1` and `V(D, a) = 0` otherwise -/
theorem preMF.disk (h : DiskDim n) : ∀ Y : LabeledExtendedSurface (Lab n),
    Y.toExtendedSurface.IsDisk → ∀ i,
      (Y.label i = one → Module.finrank ℂ ((preMF n h1 h2 h3).space Y) = 1) ∧
        (Y.label i ≠ one → Module.finrank ℂ ((preMF n h1 h2 h3).space Y) = 0) :=
  h

/-- (2.6) for `preMF`: `V(A, (a, b)) ≅ ℂ` if `a = b̂` and `V(A, (a, b)) = 0` otherwise -/
theorem preMF.annulus (h : AnnulusDim n) : ∀ Y : LabeledExtendedSurface (Lab n),
    Y.toExtendedSurface.IsAnnulus → ∀ i j, i ≠ j →
      (Y.label i = dual (Y.label j) → Module.finrank ℂ ((preMF n h1 h2 h3).space Y) = 1) ∧
        (Y.label i ≠ dual (Y.label j) → Module.finrank ℂ ((preMF n h1 h2 h3).space Y) = 0) :=
  h

end PreFunctor

end DijkgraafWitten
