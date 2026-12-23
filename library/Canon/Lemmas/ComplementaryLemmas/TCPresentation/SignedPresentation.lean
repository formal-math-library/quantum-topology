import Canon.Lemmas.TensorCat.Dual.ProductSwap
import Canon.Lemmas.TensorCat.Dual.UnitProduct
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.FunctorCommutator
import Canon.TensorCat.TC.Presentation

/-!
# Presentations with the same functor that do not differ by the exchange of the factors

Let `C` be the category of vector spaces graded by the Klein four-group. A sign `s a b` that is
multiplicative in each variable is a 2-cocycle, and so gives another monoidal structure on the
identity functor of `C`. If `s` is not symmetric, no natural isomorphism carries one monoidal
structure to the other. So `C` has a presentation as `C ⊠ Vect` and one as `Vect ⊠ C` whose
functors agree up to the exchange of the variables, while the presentations do not differ by the
exchange of the factors in the sense of `TensorCat.FinTensorCat.Product.IsFlip`.

## Main results

* `ComplementaryLemmas.TCPresentation.exists_iso_of_isFlip`: a presentation as `C ⊠ Vect` and the one
  followed by a monoidal endofunctor `F` differ by the exchange of the factors only if `F` is
  isomorphic to the identity as a monoidal functor.
* `ComplementaryLemmas.TCPresentation.exists_iso_and_not_isFlip`: the two presentations.
-/

namespace ComplementaryLemmas.TCPresentation

open CategoryTheory MonoidalCategory TensorCat
open Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k]

/-- A presentation of a finite tensor category `E` as a product, followed by a monoidal functor
from `E` to itself that is isomorphic to the identity functor. -/
def followedBy {C D E : FinTensorCat.{w, v, u} k} (T : FinTensorCat.Product C D E)
    (F : E.carrier ⥤ E.carrier) [F.Monoidal] (e : F ≅ 𝟭 E.carrier) :
    FinTensorCat.Product C D E where
  functor := T.functor ⋙ F
  isDeligneTensorProduct := T.isDeligneTensorProduct.of_iso
    (Functor.curry.mapIso (T.functor.isoWhiskerLeft e ≪≫ T.functor.rightUnitor)).symm

/-- If the unit presentation of `C` as `C ⊠ Vect` and the one followed by a monoidal functor `F`
differ by the exchange of the factors, there is a monoidal natural isomorphism from the identity
functor to `F`. -/
theorem exists_iso_of_isFlip {C : FinTensorCat.{w, w, w + 1} k}
    {T : FinTensorCat.Product C (FinTensorCat.vect k) C} (hT : T.IsRightUnit)
    (F : C.carrier ⥤ C.carrier) [F.Monoidal] (e : F ≅ 𝟭 C.carrier)
    (h : T.IsFlip (followedBy T F e).swap) :
    ∃ θ : ∀ c : C.carrier, c ≅ F.obj c,
      (∀ {c c' : C.carrier} (f : c ⟶ c'), f ≫ (θ c').hom = (θ c).hom ≫ F.map f) ∧
        ∀ c c' : C.carrier, (θ (c ⊗ c')).hom = ((θ c).hom ⊗ₘ (θ c').hom) ≫ μ F c c' := by
  obtain ⟨ψ, hψ, hψμ, -⟩ := hT
  obtain ⟨φ, hφ, hφμ, -⟩ := h
  let u := 𝟙_ (FinTensorCat.vect k).carrier
  let φ' : ∀ c v, T.functor.obj (c, v) ≅ F.obj (T.functor.obj (c, v)) := φ
  have hφ' : ∀ {c c' : C.carrier} {v v' : (FinTensorCat.vect k).carrier} (f : c ⟶ c') (g : v ⟶ v'),
      T.functor.map (Prod.mkHom f g) ≫ (φ' c' v').hom =
        (φ' c v).hom ≫ F.map (T.functor.map (Prod.mkHom f g)) := hφ
  have hφμ' : ∀ c c' : C.carrier,
      μ T.functor (c, u) (c', u) ≫ (φ' (c ⊗ c') (u ⊗ u)).hom =
        ((φ' c u).hom ⊗ₘ (φ' c' u).hom) ≫ μ F _ _ ≫ F.map (μ T.functor (c, u) (c', u)) :=
    fun c c' => (hφμ c c' u u).trans
      (congrArg (fun t => ((φ' c u).hom ⊗ₘ (φ' c' u).hom) ≫ t)
        (((followedBy T F e).swap_μ c c' u u).trans (Functor.LaxMonoidal.comp_μ _ _ _ _)))
  have hψ' : ∀ {c c' : C.carrier} (f : c ⟶ c'),
      f ≫ (ψ c').inv = (ψ c).inv ≫ T.functor.map (Prod.mkHom f (𝟙 u)) := fun f => by
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (hψ f).symm
  refine ⟨fun c => (ψ c).symm ≪≫ φ' c u ≪≫ F.mapIso (ψ c), fun {c c'} f => ?_, fun c c' => ?_⟩
  · change f ≫ (ψ c').inv ≫ (φ' c' u).hom ≫ F.map (ψ c').hom =
      ((ψ c).inv ≫ (φ' c u).hom ≫ F.map (ψ c).hom) ≫ F.map f
    rw [← Category.assoc, hψ', Category.assoc, ← Category.assoc (T.functor.map _), hφ']
    simp only [Category.assoc, ← F.map_comp]
    exact congrArg (fun t => (ψ c).inv ≫ (φ' c u).hom ≫ F.map t) (hψ f)
  · change (ψ (c ⊗ c')).inv ≫ (φ' (c ⊗ c') u).hom ≫ F.map (ψ (c ⊗ c')).hom =
      (((ψ c).inv ≫ (φ' c u).hom ≫ F.map (ψ c).hom) ⊗ₘ
        ((ψ c').inv ≫ (φ' c' u).hom ≫ F.map (ψ c').hom)) ≫ μ F c c'
    let q : T.functor.obj (c ⊗ c', u ⊗ u) ⟶ T.functor.obj (c ⊗ c', u) :=
      T.functor.map (Prod.mkHom (𝟙 (c ⊗ c')) (λ_ u).hom)
    have h₁ : μ T.functor (c, u) (c', u) ≫ q ≫ (ψ (c ⊗ c')).hom =
        (ψ c).hom ⊗ₘ (ψ c').hom := hψμ c c'
    have h₂ : q ≫ (φ' (c ⊗ c') u).hom = (φ' (c ⊗ c') (u ⊗ u)).hom ≫ F.map q := hφ' _ _
    have h₃ : ((ψ c).inv ⊗ₘ (ψ c').inv) ≫ μ T.functor (c, u) (c', u) ≫ q =
        (ψ (c ⊗ c')).inv := by
      rw [← cancel_mono (ψ (c ⊗ c')).hom, Category.assoc, Category.assoc, h₁,
        tensorHom_comp_tensorHom, Iso.inv_hom_id, Iso.inv_hom_id, Iso.inv_hom_id]
      exact id_tensorHom_id _ _
    have h₄ : (F.map (ψ c).hom ⊗ₘ F.map (ψ c').hom) ≫ μ F c c' =
        μ F _ _ ≫ F.map (μ T.functor (c, u) (c', u)) ≫ F.map q ≫ F.map (ψ (c ⊗ c')).hom := by
      rw [μ_natural, ← h₁, F.map_comp, F.map_comp]
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      h₄, ← h₃, Category.assoc, Category.assoc, ← Category.assoc q, h₂, Category.assoc,
      ← Category.assoc (μ T.functor _ _), hφμ']
    simp only [Category.assoc]

open VecG in
/-- If the identity functor of the `G`-graded vector spaces is isomorphic, as a monoidal functor,
to the same functor with the monoidal structure of a 2-cocycle `ψ`, then `ψ` is symmetric on
commuting elements. -/
theorem eq_swap_of_iso {G : Type v} [Group G] (ψ : G → G → kˣ)
    (hψ : ∀ a b c, (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c * ψ b c * ψ a (b * c) =
      (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c * ψ a b * ψ (a * b) c)
    (θ : ∀ X : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ), X ≅ (relabel 1).obj X)
    (hθ : ∀ {X Y : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ)} (f : X ⟶ Y),
      f ≫ (θ Y).hom = (θ X).hom ≫ (relabel 1).map f)
    (hθμ : letI := relabelMonoidal ψ hψ
      ∀ X Y, (θ (X ⊗ Y)).hom = ((θ X).hom ⊗ₘ (θ Y).hom) ≫ μ (relabel 1) X Y)
    {g h : G} (hgh : g * h = h * g) : ψ g h = ψ h g := by
  let m : G → k := fun g => mat (θ (single k 1 g)).hom PUnit.unit PUnit.unit
  have hm : ∀ g, m g ≠ 0 := fun g hg => by
    have h₁ := congrArg (fun t => mat t PUnit.unit PUnit.unit) (θ (single k 1 g)).hom_inv_id
    rw [mat_comp_of_forall_eq _ _ _ _ PUnit.unit (fun _ => rfl), mat_id_apply_self] at h₁
    exact left_ne_zero_of_mul_eq_one h₁ hg
  have key : ∀ g h l : G, l = g * h → m l = m g * m h * ψ g h := fun g h l hl => by
    let F : VecG k (1 : groupCohomology.mulCocycles₃ G kˣ) ⥤ VecG k 1 := relabel 1
    let σ := singleMulIso (k := k) (ω := 1) g h l hl
    let p : (single k (1 : groupCohomology.mulCocycles₃ G kˣ) g ⊗ single k 1 h).ι :=
      (PUnit.unit, PUnit.unit)
    let q : (F.obj (single k 1 l)).ι := PUnit.unit
    have h₀ : mat (tensorator (ω := 1) (ω' := 1) ψ (single k 1 g) (single k 1 h)).hom p p = ψ g h :=
      (mat_mono_apply _ (degPreserving_tensorator _ _) _ _ _).trans (if_pos rfl)
    have h₁ : mat (σ.hom ≫ (θ (single k 1 l)).hom) p q = m l :=
      (mat_comp_of_forall_eq _ _ _ _ PUnit.unit fun _ => rfl).trans
        ((congrArg (fun t => t * _) (mat_singleMulIso_hom g h l hl _ _)).trans (one_mul _))
    have h₂ : mat (θ (single k 1 g ⊗ single k 1 h)).hom p p = m g * m h * ψ g h :=
      (congrArg (fun t => mat t p p) (hθμ _ _)).trans
        ((mat_comp_of_forall_eq _ _ _ _ p fun _ => rfl).trans
          (congrArg (fun t => m g * m h * t) h₀))
    have h₃ : mat ((θ (single k 1 g ⊗ single k 1 h)).hom ≫ F.map σ.hom) p q = m g * m h * ψ g h :=
      (mat_comp_of_forall_eq _ _ _ _ p fun _ => rfl).trans
        ((congrArg (fun t => _ * t) (mat_singleMulIso_hom g h l hl _ _)).trans
          ((mul_one _).trans h₂))
    exact h₁.symm.trans ((congrArg (fun t => mat t p q) (hθ σ.hom)).trans h₃)
  have h₁ := (key g h _ rfl).symm.trans (key h g _ hgh)
  refine Units.ext (mul_left_cancel₀ (mul_ne_zero (hm g) (hm h)) (h₁.trans ?_))
  rw [mul_comm (m g)]

/-- Over a field in which `2` is not zero there are a finite tensor category `C` and presentations
of it as `C ⊠ Vect` and as `Vect ⊠ C` whose functors agree up to the exchange of the variables, but
which do not differ by the exchange of the factors: their monoidal structures are different. -/
theorem exists_iso_and_not_isFlip (h2 : (2 : k) ≠ 0) :
    ∃ (C : FinTensorCat.{w, w, w + 1} k) (T : FinTensorCat.Product C (FinTensorCat.vect k) C)
      (T' : FinTensorCat.Product (FinTensorCat.vect k) C C),
      Nonempty (T.functor ≅ CategoryTheory.Prod.swap _ _ ⋙ T'.functor) ∧ ¬ T.IsFlip T' := by
  let s : ℤˣ × ℤˣ → ℤˣ × ℤˣ → ℤˣ := fun a b => if a.1 = 1 ∨ b.2 = 1 then 1 else -1
  have hs : ∀ a b c, s b c * s a (b * c) = s a b * s (a * b) c := by decide
  let G := ULift.{w + 1} (ℤˣ × ℤˣ)
  let f : ℤˣ →* kˣ := Units.map (Int.castRingHom k)
  let ψ : G → G → kˣ := fun a b => f (s a.down b.down)
  have hψ : ∀ a b c, (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c * ψ b c * ψ a (b * c) =
      (1 : groupCohomology.mulCocycles₃ G kˣ).1 a b c * ψ a b * ψ (a * b) c := fun a b c => by
    rw [mul_assoc, mul_assoc]
    exact congrArg (_ * ·)
      ((f.map_mul _ _).symm.trans ((congrArg f (hs _ _ _)).trans (f.map_mul _ _)))
  let C := FinTensorCat.vecG k (1 : groupCohomology.mulCocycles₃ G kˣ)
  obtain ⟨T, hT⟩ := C.exists_product_isRightUnit
  let F : C.carrier ⥤ C.carrier := VecG.relabel 1
  let : F.Monoidal := VecG.relabelMonoidal ψ hψ
  let e : F ≅ 𝟭 C.carrier := Iso.refl _
  refine ⟨C, T, (followedBy T F e).swap, ⟨Iso.refl _⟩, fun h => ?_⟩
  obtain ⟨θ, hθ, hθμ⟩ := exists_iso_of_isFlip hT F e h
  have h₁ : f (s (-1, 1) (1, -1)) = f (s (1, -1) (-1, 1)) :=
    eq_swap_of_iso ψ hψ θ hθ hθμ (g := ⟨(-1, 1)⟩) (h := ⟨(1, -1)⟩) rfl
  rw [show s (-1, 1) (1, -1) = -1 by decide, show s (1, -1) (-1, 1) = 1 by decide] at h₁
  have h₂ : ((-1 : ℤ) : k) = ((1 : ℤ) : k) := congrArg Units.val h₁
  push_cast at h₂
  exact h2 (by linear_combination -h₂)

end ComplementaryLemmas.TCPresentation
