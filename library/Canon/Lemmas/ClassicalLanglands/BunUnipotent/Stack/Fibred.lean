import Canon.ClassicalLanglands.AlgebraicStack
import Canon.ClassicalLanglands.BunBorel
import Canon.Lemmas.ClassicalLanglands.BunG.Descent.Fibred

/-!
# Bundles with fixed torus bundle form a category fibred in groupoids

The induced torsor is compatible with inverse images, so the inverse image of a `B`-bundle with an
identification of its induced `T`-bundle carries one too. Hence `Bun_{N,P}` is fibred in
groupoids, as `Bun_B` is.

## Main results

* `HopfAlgebra.BorelTorus.InducesTorusTorsor.precomp`: compatibility with inverse images.
* `HopfAlgebra.BorelTorus.BunFixedTorus.isFiberedInGroupoids`: the fibre category.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands

namespace HopfAlgebra.BorelTorus

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}

/-- The map of a torsor to the one it induces, composed with a map of torsors over `f`, exhibits
the induced torsor over the composite of the maps of bases. -/
theorem InducesTorusTorsor.precomp {Y Y' Y'' : Over (Spec (CommRingCat.of k))} {q : Y' ⟶ Y}
    {f : Y'' ⟶ Y'} {E : SchemeTorsor P.borelGroup Y'} {E' : SchemeTorsor P.borelGroup Y''}
    {F : SchemeTorsor P.torusGroup Y} {h : E.tot ⟶ F.tot} (hi : InducesTorusTorsor q E F h)
    (e : SchemeTorsor.MapOver f E' E) : InducesTorusTorsor (f ≫ q) E' F (e.hom ≫ h) where
  comp_proj := by rw [Category.assoc, hi.comp_proj, reassoc_of% e.isPullback.w]
  torus_equivariant := by
    have := lift (fst E'.tot P.torusGroup ≫ e.hom) (snd E'.tot P.torusGroup) ≫=
      hi.torus_equivariant
    simp only [comp_lift_assoc, lift_fst, lift_fst_assoc, lift_snd_assoc,
      Category.assoc] at this
    rw [reassoc_of% e.act_hom, comp_lift_assoc]
    simpa using this
  radical_invariant := by
    have := lift (fst E'.tot P.radicalGroup ≫ e.hom) (snd E'.tot P.radicalGroup) ≫=
      hi.radical_invariant
    simp only [comp_lift_assoc, lift_fst, lift_fst_assoc, lift_snd_assoc,
      Category.assoc] at this
    rw [reassoc_of% e.act_hom, comp_lift_assoc]
    simpa using this

namespace BunFixedTorus

variable {C : Over (Spec (CommRingCat.of k))} {F : SchemeTorsor P.torusGroup C}

/-- The inverse image of an object along a map of test schemes. -/
def pullback (a : BunFixedTorus P C F) {S : Over (Spec (CommRingCat.of k))}
    (f : S ⟶ a.bundle.base) : BunFixedTorus P C F where
  bundle := ⟨S, a.bundle.torsor.pullback (C ◁ f)⟩
  toFixed := a.bundle.torsor.pullbackFst (C ◁ f) ≫ a.toFixed
  induces := by
    have := a.induces.precomp (SchemeTorsor.MapOver.ofPullback a.bundle.torsor (C ◁ f))
    rwa [whiskerLeft_fst] at this

/-- The map from the inverse image. -/
def pullbackHom (a : BunFixedTorus P C F) {S : Over (Spec (CommRingCat.of k))}
    (f : S ⟶ a.bundle.base) : a.pullback f ⟶ a where
  bundle := ⟨f, SchemeTorsor.MapOver.ofPullback _ _⟩
  hom_toFixed := rfl

/-- A morphism lifts a map of test schemes exactly when its map of bundles does. -/
theorem isHomLift_toBun_iff {a b : BunFixedTorus P C F} {R S : Over (Spec (CommRingCat.of k))}
    (f : R ⟶ S) (φ : a ⟶ b) :
    (Bun.toBase (C := C) (G := P.borelGroup)).IsHomLift f φ.bundle ↔ toBase.IsHomLift f φ := by
  constructor
  · intro h
    have h₁ := IsHomLift.domain_eq (Bun.toBase (C := C) (G := P.borelGroup)) f φ.bundle
    have h₂ := IsHomLift.codomain_eq (Bun.toBase (C := C) (G := P.borelGroup)) f φ.bundle
    exact IsHomLift.of_fac toBase f φ h₁ h₂
      (IsHomLift.fac (Bun.toBase (C := C) (G := P.borelGroup)) f φ.bundle)
  · intro h
    have h₁ := IsHomLift.domain_eq toBase f φ
    have h₂ := IsHomLift.codomain_eq toBase f φ
    exact IsHomLift.of_fac (Bun.toBase (C := C) (G := P.borelGroup)) f φ.bundle h₁ h₂
      (IsHomLift.fac toBase f φ)

/-- A morphism of `B`-bundles into the bundle of an object, under another, is one of objects. -/
def homOfBundle {a b c : BunFixedTorus P C F} (φ : b ⟶ c) (φ' : a ⟶ c)
    (χ : a.bundle ⟶ b.bundle) (hχ : χ ≫ φ.bundle = φ'.bundle) : a ⟶ b where
  bundle := χ
  hom_toFixed := by
    rw [← φ.hom_toFixed, ← φ'.hom_toFixed, ← hχ, Bun.comp_hom, Category.assoc]

/-- `Bun_{N,P}` is fibred in groupoids. -/
instance isFiberedInGroupoids :
    (toBase (P := P) (C := C) (F := F)).IsFiberedInGroupoids where
  exists_lift {a S} f := ⟨a.pullback f, a.pullbackHom f,
    IsHomLift.map toBase (a.pullbackHom f)⟩
  isStronglyCartesian {b c} φ :=
    { toIsHomLift := IsHomLift.map toBase φ
      universal_property' := fun {a} g φ' h => by
        have hc : (Bun.toBase (C := C) (G := P.borelGroup)).IsStronglyCartesian φ.bundle.base
            φ.bundle := Functor.IsFiberedInGroupoids.isStronglyCartesian φ.bundle
        have h' := (isHomLift_toBun_iff _ _).mpr h
        obtain ⟨χ, ⟨hl, hfac⟩, huniq⟩ :=
          @Functor.IsStronglyCartesian.universal_property' _ _ _ _ _ _ _ _ _ _ _ hc a.bundle g
            φ'.bundle h'
        refine ⟨homOfBundle φ φ' χ hfac, ⟨(isHomLift_toBun_iff _ _).mp hl, Hom.ext hfac⟩, ?_⟩
        rintro ψ ⟨hψ, rfl⟩
        exact Hom.ext (huniq ψ.bundle ⟨(isHomLift_toBun_iff _ _).mpr hψ, rfl⟩) }

end BunFixedTorus

end HopfAlgebra.BorelTorus
