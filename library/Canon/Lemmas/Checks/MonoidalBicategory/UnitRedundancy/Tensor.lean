/-
Triangles over an object under the tensor product of a bicategory.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Triangles

/-!
# The tensor of triangles

* `tensorTri`: the tensor of two triangles.
* `respects_tensorIso3`, `respects_of_tensorIso3`: the tensor of two 2-cells with the shape of a
  pentagonator respects the tensors of their triangles, and conversely.
* `respects_assocNat`: the naturality cells of the associator respect tensors of three triangles.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Checks.MonoidalBicategory

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

/-- The tensor of two triangles. -/
def tensorTri {a b t a' b' t' : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t} {f' : a' ⟶ b'}
    {p' : a' ⟶ t'} {q' : b' ⟶ t'} (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') :
    S.tensorHom f f' ≫ S.tensorHom q q' ≅ S.tensorHom p p' :=
  tensorator S.tensor f q f' q' ≪≫ S.tensorHomIso θ θ'

/-- The tensor of two triangles, each followed by a 1-cell. -/
theorem carries_tensorTri_triPost {a b s t a' b' s' t' : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ t}
    {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ t'} (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') (k : t ⟶ s)
    (k' : t' ⟶ s') :
    Carries (tensorTri S (triPost θ k) (triPost θ' k'))
      (triPost (tensorTri S θ θ') (S.tensorHom k k')) (tensorator S.tensor q k q' k').symm
      (tensorator S.tensor p k p' k').symm := by
  have h := carries_mapTri_triPost S.tensor (f := f ×ₘ f') (p := p ×ₘ p') (q := q ×ₘ q')
    (Iso.prod θ θ') (k ×ₘ k')
  rw [triPost_prod] at h
  exact h

/-- The tensor of two inverse squares, read as triangles. -/
theorem carries_tensorTri_symm {a b s t a' b' s' t' : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ s}
    {r : t ⟶ s} {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ s'} {r' : t' ⟶ s'} (n : p ≫ r ≅ f ≫ q)
    (n' : p' ≫ r' ≅ f' ≫ q') :
    Carries (tensorTri S n.symm n'.symm) (S.tensorNat n n').symm (Iso.refl _)
      (tensorator S.tensor p r p' r').symm :=
  carries_mapTri_symm S.tensor (f := f ×ₘ f') (p := p ×ₘ p') (q := q ×ₘ q') (r := r ×ₘ r')
    (Iso.prod n n')

/-- The tensor of two squares, read as triangles. -/
theorem carries_tensorTri_square {a b s t a' b' s' t' : M} {f : a ⟶ b} {p : a ⟶ t} {q : b ⟶ s}
    {r : t ⟶ s} {f' : a' ⟶ b'} {p' : a' ⟶ t'} {q' : b' ⟶ s'} {r' : t' ⟶ s'} (n : f ≫ q ≅ p ≫ r)
    (n' : f' ≫ q' ≅ p' ≫ r') :
    Carries (tensorTri S n n') (S.tensorNat n n') (Iso.refl _)
      (tensorator S.tensor p r p' r').symm := by
  simp [Carries, tensorTri, TensorAssociator.tensorNat]

variable {S} in
/-- The inverse of the tensor of two squares. -/
theorem tensorNat_symm {a b a' b' c d c' d' : M} {u : a ⟶ a'} {u' : b ⟶ b'} {x : a ⟶ b}
    {x' : a' ⟶ b'} {v : c ⟶ c'} {v' : d ⟶ d'} {y : c ⟶ d} {y' : c' ⟶ d'} (n : u ≫ x' ≅ x ≫ u')
    (m : v ≫ y' ≅ y ≫ v') : (S.tensorNat n m).symm = S.tensorNat n.symm m.symm := by
  ext
  simp only [TensorAssociator.tensorNat, Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    Category.assoc]
  rfl

section Pentagon

variable {a b c d e t a' b' c' d' e' t' : M}
  {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ e} {y₂ : e ⟶ d}
  {x₁' : a' ⟶ b'} {x₂' : b' ⟶ c'} {x₃' : c' ⟶ d'} {y₁' : a' ⟶ e'} {y₂' : e' ⟶ d'}
  {π : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂} {π' : x₁' ≫ x₂' ≫ x₃' ≅ y₁' ≫ y₂'}
  {p₁ : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {p₅ : e ⟶ t}
  {p₁' : a' ⟶ t'} {p₂' : b' ⟶ t'} {p₃' : c' ⟶ t'} {p₄' : d' ⟶ t'} {p₅' : e' ⟶ t'}
  {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ p₅ ≅ p₁}
  {ψ₂ : y₂ ≫ p₄ ≅ p₅}
  {φ₁' : x₁' ≫ p₂' ≅ p₁'} {φ₂' : x₂' ≫ p₃' ≅ p₂'} {φ₃' : x₃' ≫ p₄' ≅ p₃'} {ψ₁' : y₁' ≫ p₅' ≅ p₁'}
  {ψ₂' : y₂' ≫ p₄' ≅ p₅'}

/-- A tensor of two pentagons and triangles, in terms of the composite triangles. -/
theorem respects_tensorIso3_iff :
    Respects (triComp (tensorTri S φ₁ φ₁') (triComp (tensorTri S φ₂ φ₂') (tensorTri S φ₃ φ₃')))
        (triComp (tensorTri S ψ₁ ψ₁') (tensorTri S ψ₂ ψ₂')) (S.tensorIso3 π π').hom ↔
      Respects
        (mapTri S.tensor (f := (x₁ ≫ x₂ ≫ x₃) ×ₘ (x₁' ≫ x₂' ≫ x₃')) (p := p₁ ×ₘ p₁')
          (q := p₄ ×ₘ p₄') (Iso.prod (triComp φ₁ (triComp φ₂ φ₃)) (triComp φ₁' (triComp φ₂' φ₃'))))
        (mapTri S.tensor (f := (y₁ ≫ y₂) ×ₘ (y₁' ≫ y₂')) (p := p₁ ×ₘ p₁') (q := p₄ ×ₘ p₄')
          (Iso.prod (triComp ψ₁ ψ₂) (triComp ψ₁' ψ₂')))
        (S.tensor.map₂ (π.hom ×ₘ π'.hom)) := by
  simp only [← triComp_prod]
  exact respects_mapPent_iff

/-- The tensor of two pentagons respects the tensors of their triangles. -/
theorem respects_tensorIso3
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom)
    (h' : Respects (triComp φ₁' (triComp φ₂' φ₃')) (triComp ψ₁' ψ₂') π'.hom) :
    Respects (triComp (tensorTri S φ₁ φ₁') (triComp (tensorTri S φ₂ φ₂') (tensorTri S φ₃ φ₃')))
      (triComp (tensorTri S ψ₁ ψ₁') (tensorTri S ψ₂ ψ₂')) (S.tensorIso3 π π').hom :=
  (respects_tensorIso3_iff S).2 (respects_prod h h').map

/-- If a tensor of two pentagons respects the tensors of triangles and the first pentagon its
triangles, then so does the second, provided that tensoring with the first apex is faithful. -/
theorem respects_of_tensorIso3 (hT : ∀ {x y : a' ⟶ t'} (θ θ' : x ⟶ y),
      S.tensor.map₂ (f := p₁ ×ₘ x) (g := p₁ ×ₘ y) (𝟙 p₁ ×ₘ θ) =
        S.tensor.map₂ (f := p₁ ×ₘ x) (g := p₁ ×ₘ y) (𝟙 p₁ ×ₘ θ') → θ = θ')
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom)
    (h' : Respects (triComp (tensorTri S φ₁ φ₁') (triComp (tensorTri S φ₂ φ₂')
      (tensorTri S φ₃ φ₃'))) (triComp (tensorTri S ψ₁ ψ₁') (tensorTri S ψ₂ ψ₂'))
      (S.tensorIso3 π π').hom) :
    Respects (triComp φ₁' (triComp φ₂' φ₃')) (triComp ψ₁' ψ₂') π'.hom := by
  have H := ((respects_tensorIso3_iff S).1 h').map₂_eq
  refine hT _ _ ?_
  have e : ∀ {x y : a' ⟶ t'} (θ : x ⟶ y), (𝟙 p₁ ×ₘ θ : (p₁ ×ₘ x) ⟶ (p₁ ×ₘ y)) =
    ((triComp φ₁ (triComp φ₂ φ₃)).inv ×ₘ 𝟙 x : (p₁ ×ₘ x) ⟶ (_ ×ₘ x)) ≫
      ((triComp φ₁ (triComp φ₂ φ₃)).hom ×ₘ θ : (_ ×ₘ x) ⟶ (p₁ ×ₘ y)) := by
    intro x y θ
    exact Prod.ext (Iso.inv_hom_id _).symm (Category.id_comp _).symm
  rw [e, e, S.tensor.map₂_comp, S.tensor.map₂_comp]
  congr 1
  refine Eq.trans ?_ H
  exact congrArg S.tensor.map₂ (Prod.ext h.symm rfl)

/-- The same with the two factors exchanged. -/
theorem respects_of_tensorIso3_left (hT : ∀ {x y : a ⟶ t} (θ θ' : x ⟶ y),
      S.tensor.map₂ (f := x ×ₘ p₁') (g := y ×ₘ p₁') (θ ×ₘ 𝟙 p₁') =
        S.tensor.map₂ (f := x ×ₘ p₁') (g := y ×ₘ p₁') (θ' ×ₘ 𝟙 p₁') → θ = θ')
    (h : Respects (triComp φ₁' (triComp φ₂' φ₃')) (triComp ψ₁' ψ₂') π'.hom)
    (h' : Respects (triComp (tensorTri S φ₁ φ₁') (triComp (tensorTri S φ₂ φ₂')
      (tensorTri S φ₃ φ₃'))) (triComp (tensorTri S ψ₁ ψ₁') (tensorTri S ψ₂ ψ₂'))
      (S.tensorIso3 π π').hom) :
    Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ ψ₂) π.hom := by
  have H := ((respects_tensorIso3_iff S).1 h').map₂_eq
  refine hT _ _ ?_
  have e : ∀ {x y : a ⟶ t} (θ : x ⟶ y), (θ ×ₘ 𝟙 p₁' : (x ×ₘ p₁') ⟶ (y ×ₘ p₁')) =
    (𝟙 x ×ₘ (triComp φ₁' (triComp φ₂' φ₃')).inv : (x ×ₘ p₁') ⟶ (x ×ₘ _)) ≫
      (θ ×ₘ (triComp φ₁' (triComp φ₂' φ₃')).hom : (x ×ₘ _) ⟶ (y ×ₘ p₁')) := by
    intro x y θ
    exact Prod.ext (Category.id_comp _).symm (Iso.inv_hom_id _).symm
  rw [e, e, S.tensor.map₂_comp, S.tensor.map₂_comp]
  congr 1
  refine Eq.trans ?_ H
  exact congrArg S.tensor.map₂ (Prod.ext rfl h.symm)

end Pentagon

section Associator

variable {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ : M} {f : X ⟶ X₁} {q : X₁ ⟶ X₂} {p : X ⟶ X₂} {f' : Y ⟶ Y₁}
  {q' : Y₁ ⟶ Y₂} {p' : Y ⟶ Y₂} {f'' : Z ⟶ Z₁} {q'' : Z₁ ⟶ Z₂} {p'' : Z ⟶ Z₂}

/-- The image of three triangles under `(− ⊗ −) ⊗ −`. -/
theorem mapTri_tensorLeftAssoc (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') (θ'' : f'' ≫ q'' ≅ p'') :
    mapTri (tensorLeftAssoc S.tensor) (f := (f ×ₘ f') ×ₘ f'') (p := (p ×ₘ p') ×ₘ p'')
      (q := (q ×ₘ q') ×ₘ q'') (Iso.prod (Iso.prod θ θ') θ'') =
      tensorTri S (tensorTri S θ θ') θ'' := by
  ext
  show ((S.tensor.mapComp (S.tensorHom f f' ×ₘ f'') (S.tensorHom q q' ×ₘ q'')).inv ≫
      S.tensor.map₂ ((S.tensor.mapComp (f ×ₘ f') (q ×ₘ q')).inv ×ₘ 𝟙 (f'' ≫ q''))) ≫
      S.tensor.map₂ (S.tensor.map₂ (θ.hom ×ₘ θ'.hom) ×ₘ θ''.hom) = _
  rw [Category.assoc, ← S.tensor.map₂_comp]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t) (Prod.ext rfl (Category.id_comp _))

/-- The image of three triangles under `− ⊗ (− ⊗ −)`. -/
theorem mapTri_tensorRightAssoc (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') (θ'' : f'' ≫ q'' ≅ p'') :
    mapTri (tensorRightAssoc S.tensor) (f := (f ×ₘ f') ×ₘ f'') (p := (p ×ₘ p') ×ₘ p'')
      (q := (q ×ₘ q') ×ₘ q'') (Iso.prod (Iso.prod θ θ') θ'') =
      tensorTri S θ (tensorTri S θ' θ'') := by
  ext
  refine (congrArg (· ≫ S.tensor.map₂ (θ.hom ×ₘ S.tensor.map₂ (θ'.hom ×ₘ θ''.hom)))
    (S.tensorRightAssoc_mapComp_inv f f' f'' q q' q'')).trans ?_
  show ((tensorator S.tensor f q (S.tensorHom f' f'') (S.tensorHom q' q'')).hom ≫
      S.tensor.map₂ (𝟙 (f ≫ q) ×ₘ (tensorator S.tensor f' q' f'' q'').hom)) ≫
      S.tensor.map₂ (θ.hom ×ₘ S.tensor.map₂ (θ'.hom ×ₘ θ''.hom)) = _
  rw [Category.assoc, ← S.tensor.map₂_comp]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t) (Prod.ext (Category.id_comp _) rfl)

/-- The naturality cells of the associator respect the tensors of three triangles. -/
theorem respects_assocNat (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') (θ'' : f'' ≫ q'' ≅ p'') :
    Respects
      (triComp (triPost (tensorTri S (tensorTri S θ θ') θ'') (S.assocApp X₂ Y₂ Z₂))
        (S.assocNat q q' q'').symm)
      (triComp (S.assocNat p p' p'').symm (tensorTri S θ (tensorTri S θ' θ'')))
      (S.assocNat f f' f'').hom := by
  rw [← mapTri_tensorLeftAssoc, ← mapTri_tensorRightAssoc]
  exact respects_naturality S.associator.hom (f := (f ×ₘ f') ×ₘ f'') (p := (p ×ₘ p') ×ₘ p'')
      (q := (q ×ₘ q') ×ₘ q'') (Iso.prod (Iso.prod θ θ') θ'')

end Associator

end Checks.MonoidalBicategory
