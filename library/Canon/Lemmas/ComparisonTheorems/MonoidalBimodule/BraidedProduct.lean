/-
Two finite braided monoidal categories have a Deligne product with the componentwise braiding.
-/
import Canon.Lemmas.BraidedDualizability.ProductExtension.Glue
import Canon.Lemmas.PrTensor.ImageHalfBraiding
import Canon.Lemmas.TensorCat.Dual.ProductMonoidal
import Canon.Lemmas.TensorCat.Finite.DeligneExistence
import Canon.TensorCat.ProdBraided

/-!
# Existence of the Deligne product of two braided categories

* `ComparisonTheorems.MonoidalBimodule.exists_braidedCategory_of_isRexDense`: the braiding of a monoidal
  category `X` extends along a dense monoidal functor `U : X ⥤ E` to a braiding of `E`.
* `ComparisonTheorems.MonoidalBimodule.exists_braidedProduct`: two finite braided monoidal categories have
  a Deligne product with the componentwise tensor product and braiding.
-/

noncomputable section

namespace ComparisonTheorems.MonoidalBimodule

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal
open BraidedDualizability.ProductExtension (pairBraiding)

universe w v u v₁ u₁

section Dense

variable {k : Type w} [Field k] {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
  [BraidedCategory X] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] {U : X ⥤ E} [U.Monoidal]

/-- The half-braiding of an object of a braided category that is given by the braiding. -/
def braidingAt (x : X) : HalfBraiding x :=
  (Center.ofBraidedObj x).2

omit [Preadditive E] in
/-- The image of the braiding under a monoidal functor satisfies the reverse hexagon identity. -/
theorem imageHalfBraiding_braidingAt (x y z : X) :
    μ U x y ▷ U.obj z ≫ (imageHalfBraiding U (braidingAt (x ⊗ y)) z).hom =
      ((α_ (U.obj x) (U.obj y) (U.obj z)).hom ≫
        U.obj x ◁ (imageHalfBraiding U (braidingAt y) z).hom ≫
          (α_ (U.obj x) (U.obj z) (U.obj y)).inv ≫
            (imageHalfBraiding U (braidingAt x) z).hom ▷ U.obj y ≫
              (α_ (U.obj z) (U.obj x) (U.obj y)).hom) ≫ U.obj z ◁ μ U x y := by
  have h : ((braidingAt (x ⊗ y)).β z).hom =
      ((Center.ofBraidedObj x ⊗ Center.ofBraidedObj y).2.β z).hom :=
    BraidedCategory.braiding_tensor_left_hom x y z
  refine Eq.trans ?_
    (imageHalfBraiding_tensor' U (Center.ofBraidedObj x) (Center.ofBraidedObj y) z)
  rw [imageHalfBraiding_hom, imageHalfBraiding_hom, h]
  rfl

/-- Let `U : X ⥤ E` be a monoidal functor that is dense for right exact functors, where the tensor
product of `E` is right exact and linear in each variable. A braiding of `X` extends to a braiding
of `E`. -/
theorem exists_braidedCategory_of_isRexDense (hU : IsRexDense k U)
    (hL : ∃ a : Abelian E, a.toPreadditive = ‹Preadditive E›)
    (hE : IsRightExactBilinear k (curriedTensor E)) :
    ∃ _ : BraidedCategory E, ∀ x y : X,
      μ U x y ≫ U.map (β_ x y).hom = (β_ (U.obj x) (U.obj y)).hom ≫ μ U y x := by
  obtain ⟨φ, hφ⟩ := hU.exists_natIso₂ hU hL (F := curriedTensor E) (G := (curriedTensor E).flip)
    hE ⟨hE.2, hE.1⟩ (fun x y => imageHalfBraiding U (braidingAt x) y)
    (fun {x x'} f y => imageHalfBraiding_comm U (braidingAt x) (braidingAt x') f
      (fun z => BraidedCategory.braiding_naturality_left f z) y)
    (fun x _ _ g => imageHalfBraiding_naturality U (braidingAt x) g)
  let c (p q : E) : p ⊗ q ⟶ q ⊗ p := (φ.hom.app p).app q
  have hc (x y : X) : c (U.obj x) (U.obj y) =
      (imageHalfBraiding U (braidingAt x) y).hom := hφ x y
  have hl {p p' : E} (f : p ⟶ p') (q : E) : f ▷ q ≫ c p' q = c p q ≫ q ◁ f :=
    congrArg (fun t => NatTrans.app t q) (φ.hom.naturality f)
  have hr (p : E) {q q' : E} (g : q ⟶ q') : p ◁ g ≫ c p q' = c p q ≫ g ▷ p :=
    (φ.hom.app p).naturality g
  have hepi {p p' q q' : E} (f : p ⟶ p') (g : q ⟶ q') [Epi f] [Epi g] : Epi (f ⊗ₘ g) := by
    have := (hE.1 p').preservesEpimorphisms
    have := (hE.2 q).preservesEpimorphisms
    have h₁ : Epi (f ▷ q) := ((curriedTensor E).flip.obj q).map_epi f
    have h₂ : Epi (p' ◁ g) := ((curriedTensor E).obj p').map_epi g
    rw [tensorHom_def]
    exact epi_comp _ _
  have hn {p p' q q' : E} (f : p ⟶ p') (g : q ⟶ q') : (f ⊗ₘ g) ≫ c p' q' = c p q ≫ (g ⊗ₘ f) := by
    rw [tensorHom_def, tensorHom_def', Category.assoc, hr, reassoc_of% (hl f q)]
  let b : BraidedCategory E :=
    { braiding := fun p q => (φ.app p).app q
      braiding_naturality_right := fun p _ _ g => hr p g
      braiding_naturality_left := fun f q => hl f q
      hexagon_forward := fun p q r => by
        change (α_ p q r).hom ≫ c p (q ⊗ r) ≫ (α_ q r p).hom =
          c p q ▷ r ≫ (α_ q p r).hom ≫ q ◁ c p r
        obtain ⟨x, f, hf⟩ := hU.1 p
        obtain ⟨y, g, hg⟩ := hU.1 q
        obtain ⟨z, t, ht⟩ := hU.1 r
        have := hepi f g
        have := hepi (f ⊗ₘ g) t
        have h₁ : (α_ (U.obj x) (U.obj y) (U.obj z)).hom ≫ c (U.obj x) (U.obj y ⊗ U.obj z) ≫
            (α_ (U.obj y) (U.obj z) (U.obj x)).hom = c (U.obj x) (U.obj y) ▷ U.obj z ≫
              (α_ (U.obj y) (U.obj x) (U.obj z)).hom ≫ U.obj y ◁ c (U.obj x) (U.obj z) := by
          have h₂ := imageHalfBraiding_tensor U (braidingAt x) y z
          rw [← hc, ← hc, ← hc, reassoc_of% (hr (U.obj x) (μ U y z)), ← comp_whiskerRight,
            Functor.Monoidal.μ_δ, id_whiskerRight, Category.comp_id] at h₂
          rw [h₂]
          simp
        rw [← cancel_epi ((f ⊗ₘ g) ⊗ₘ t), associator_naturality_assoc, reassoc_of% (hn f (g ⊗ₘ t)),
          associator_naturality, reassoc_of% h₁, tensorHom_comp_whiskerRight_assoc, hn f g,
          ← whiskerRight_comp_tensorHom_assoc, associator_naturality_assoc,
          tensorHom_comp_whiskerLeft, hn f t, ← whiskerLeft_comp_tensorHom]
      hexagon_reverse := fun p q r => by
        change (α_ p q r).inv ≫ c (p ⊗ q) r ≫ (α_ r p q).inv =
          p ◁ c q r ≫ (α_ p r q).inv ≫ c p r ▷ q
        obtain ⟨x, f, hf⟩ := hU.1 p
        obtain ⟨y, g, hg⟩ := hU.1 q
        obtain ⟨z, t, ht⟩ := hU.1 r
        have := hepi g t
        have := hepi f (g ⊗ₘ t)
        have h₁ : (α_ (U.obj x) (U.obj y) (U.obj z)).inv ≫ c (U.obj x ⊗ U.obj y) (U.obj z) ≫
            (α_ (U.obj z) (U.obj x) (U.obj y)).inv = U.obj x ◁ c (U.obj y) (U.obj z) ≫
              (α_ (U.obj x) (U.obj z) (U.obj y)).inv ≫ c (U.obj x) (U.obj z) ▷ U.obj y := by
          have h₂ := imageHalfBraiding_braidingAt (U := U) x y z
          rw [← hc, ← hc, ← hc, hl, cancel_mono] at h₂
          rw [h₂]
          simp
        rw [← cancel_epi (f ⊗ₘ (g ⊗ₘ t)), associator_inv_naturality_assoc,
          reassoc_of% (hn (f ⊗ₘ g) t), associator_inv_naturality, reassoc_of% h₁,
          tensorHom_comp_whiskerLeft_assoc, hn g t, ← whiskerLeft_comp_tensorHom_assoc,
          associator_inv_naturality_assoc, tensorHom_comp_whiskerRight, hn f t,
          ← whiskerRight_comp_tensorHom] }
  refine ⟨b, fun x y => ?_⟩
  change _ = c (U.obj x) (U.obj y) ≫ μ U y x
  rw [hc, imageHalfBraiding_hom, Category.assoc, Category.assoc, Functor.Monoidal.δ_μ,
    Category.comp_id]
  rfl

end Dense

section Product

variable (k : Type w) [Field k]
  (A : Type (v + 1)) [Category.{v} A] [Preadditive A] [Linear k A] [IsFiniteAbelian k A]
  [MonoidalCategory A] [BraidedCategory A]
  (B : Type (v + 1)) [Category.{v} B] [Preadditive B] [Linear k B] [IsFiniteAbelian k B]
  [MonoidalCategory B] [BraidedCategory B]

/-- Two finite braided monoidal categories `A` and `B`, with tensor products that are right exact
and linear in each variable, have a Deligne product `(a, b) ↦ a ⊠ b` with the componentwise tensor
product and braiding. It is again a finite braided monoidal category of this kind. -/
theorem exists_braidedProduct (hA : IsRightExactBilinear k (curriedTensor A))
    (hB : IsRightExactBilinear k (curriedTensor B)) :
    ∃ (E : Type (v + 1)) (_ : Category.{v} E) (_ : Preadditive E) (_ : Linear k E)
      (_ : MonoidalCategory E) (_ : BraidedCategory E) (K : A × B ⥤ E) (_ : K.Monoidal),
      IsFiniteAbelian k E ∧ IsRightExactBilinear k (curriedTensor E) ∧
        IsDeligneTensorProduct k (Functor.curry.obj K) ∧ IsProdBraided K := by
  obtain ⟨E, _, _, _, T, hf, hT⟩ := IsFiniteAbelian.exists_isDeligneTensorProduct k A B
  obtain ⟨_, _, hE⟩ := hT.exists_monoidalCategory hA hB
  let _ : BraidedCategory (A × B) := pairBraiding
  obtain ⟨b, hb⟩ := exists_braidedCategory_of_isRexDense hT.isRexDense hT.abelian hE
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, b, Functor.uncurry.obj T,
    inferInstance, hf, hE, by rwa [Functor.curry_obj_uncurry_obj],
    fun x x' y y' => hb (x, y) (x', y')⟩

end Product

end ComparisonTheorems.MonoidalBimodule

end
