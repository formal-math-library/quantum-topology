/-
Comparisons of the values at composites of morphisms of families of half planes.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Elementary
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Comparison

/-!
# Coherent comparisons of values

The values of a cocone at morphisms of families of half planes form an algebra when the value at
a composite is compared with the composite of the values, coherently and extending the actions of
renumbering, splitting and forgetting.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.idAt`, `inertAt`, `mergeAt`, `dropAt`: the values at the
  identity and at the generators.
* `HalfPlane.ValComparison`: coherent comparisons for composites.
-/

open CategoryTheory MonoidalCategory Canon

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe w v u

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  (σ : DiscCocone k A A orientation) (ψ : σ.oneDisc whole ≅ 𝟭 A)

open scoped Classical in
/-- The value at any one disc, from that at the whole one. -/
def atWhole (e : DiscEmbeddings orientation 1) : σ.oneDisc e ≅ 𝟭 A :=
  if h : e = whole then eqToIso (congrArg σ.oneDisc h) ≪≫ ψ
  else
    haveI := pattern.pathConnectedSpace_discEmbeddings_pattern 1
    oneDiscMove σ (Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath e whole)) ≪≫ ψ

/-- The given comparison is kept at the whole disc. -/
theorem atWhole_whole : atWhole σ ψ whole = ψ :=
  (dif_pos rfl).trans (Iso.refl_trans ψ)

variable {l m : ℕ}

/-- The value at the identity. -/
def idAt (n : ℕ) : (Val σ n n).obj ⟨Mor.id n⟩ ≅ 𝟭 (Fin n → A) :=
  idIso σ (atWhole σ ψ)

/-- The value at a renumbering. -/
def inertAt (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) :
    (Val σ l m).obj ⟨Mor.inert q h⟩ ≅ inertLabel q h :=
  eqToIso (congrArg (fun f => (Val σ l m).obj ⟨f⟩) (Mor.comp_id (Mor.inert q h)).symm) ≪≫
    (inertIso σ q h).app ⟨Mor.id m⟩ ≪≫ Functor.isoWhiskerLeft _ (idAt σ ψ m) ≪≫
      Functor.rightUnitor _

/-- The value at the splitting of the first disc. -/
def mergeAt (r : ℕ) : (Val σ (r + 2) (r + 1)).obj ⟨pairMor r⟩ ≅ DiscTuple.merge A r :=
  eqToIso (congrArg (fun f => (Val σ (r + 2) (r + 1)).obj ⟨f⟩) (Mor.comp_id (pairMor r)).symm) ≪≫
    (pairIso σ r).app ⟨Mor.id (r + 1)⟩ ≪≫ Functor.isoWhiskerLeft _ (idAt σ ψ (r + 1)) ≪≫
      Functor.rightUnitor _

/-- The value at the forgetting of the first disc. -/
def dropAt (r : ℕ) : (Val σ r (r + 1)).obj ⟨dropMor r⟩ ≅ DiscTuple.addUnit A r :=
  eqToIso (congrArg (fun f => (Val σ r (r + 1)).obj ⟨f⟩) (Mor.comp_id (dropMor r)).symm) ≪≫
    (dropIso σ r).app ⟨Mor.id (r + 1)⟩ ≪≫ Functor.isoWhiskerLeft _ (idAt σ ψ (r + 1)) ≪≫
      Functor.rightUnitor _

/-- Coherent comparisons of the values at composites, extending the actions of the generators. -/
structure ValComparison where
  /-- The comparison at a composite. -/
  comp : ∀ {l m n : ℕ} (f : Mor l m) (g : Mor m n),
    (Val σ l n).obj ⟨f.comp g⟩ ≅ (Val σ l m).obj ⟨f⟩ ⋙ (Val σ m n).obj ⟨g⟩
  comp_left : ∀ {l m n : ℕ} {f f' : Mor l m} (γ : Path f f') (g : Mor m n),
    (Val σ l n).map (X := ⟨f.comp g⟩) (Y := ⟨f'.comp g⟩)
        (Path.Homotopic.Quotient.mk (γ.map (Mor.postMap g).continuous)) ≫ (comp f' g).hom =
      (comp f g).hom ≫ Functor.whiskerRight
        ((Val σ l m).map (X := ⟨f⟩) (Y := ⟨f'⟩) (Path.Homotopic.Quotient.mk γ)) _
  comp_right : ∀ {l m n : ℕ} (f : Mor l m) {g g' : Mor m n} (γ : Path g g'),
    (Val σ l n).map (X := ⟨f.comp g⟩) (Y := ⟨f.comp g'⟩)
        (Path.Homotopic.Quotient.mk (γ.map (Mor.preMap f).continuous)) ≫ (comp f g').hom =
      (comp f g).hom ≫ Functor.whiskerLeft _
        ((Val σ m n).map (X := ⟨g⟩) (Y := ⟨g'⟩) (Path.Homotopic.Quotient.mk γ))
  assoc : ∀ {l m n p : ℕ} (f : Mor l m) (g : Mor m n) (h : Mor n p),
    (comp (f.comp g) h).hom ≫ Functor.whiskerRight (comp f g).hom _ ≫
        (Functor.associator _ _ _).hom =
      eqToHom (congrArg (fun a => (Val σ l p).obj ⟨a⟩) (Mor.comp_assoc f g h)) ≫
        (comp f (g.comp h)).hom ≫ Functor.whiskerLeft _ (comp g h).hom
  id_comp : ∀ {m n : ℕ} (g : Mor m n),
    (comp (Mor.id m) g).hom ≫ Functor.whiskerRight (idAt σ ψ m).hom _ ≫
        (Functor.leftUnitor _).hom =
      eqToHom (congrArg (fun a => (Val σ m n).obj ⟨a⟩) (Mor.id_comp g))
  comp_id : ∀ {m n : ℕ} (f : Mor m n),
    (comp f (Mor.id n)).hom ≫ Functor.whiskerLeft _ (idAt σ ψ n).hom ≫
        (Functor.rightUnitor _).hom =
      eqToHom (congrArg (fun a => (Val σ m n).obj ⟨a⟩) (Mor.comp_id f))
  comp_inert : ∀ {l m n : ℕ} (q : Fin l → Option (Fin m)) (h : Mor.IsInert q) (g : Mor m n),
    (comp (Mor.inert q h) g).hom ≫ Functor.whiskerRight (inertAt σ ψ q h).hom _ =
      (inertIso σ q h).hom.app ⟨g⟩
  comp_pair : ∀ {r n : ℕ} (g : Mor (r + 1) n),
    (comp (pairMor r) g).hom ≫ Functor.whiskerRight (mergeAt σ ψ r).hom _ =
      (pairIso σ r).hom.app ⟨g⟩
  comp_drop : ∀ {r n : ℕ} (g : Mor (r + 1) n),
    (comp (dropMor r) g).hom ≫ Functor.whiskerRight (dropAt σ ψ r).hom _ =
      (dropIso σ r).hom.app ⟨g⟩

end FactorizationHomology.Bridge.HalfPlane

end
