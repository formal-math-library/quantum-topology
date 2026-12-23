/-
Sections of the families of group elements with a label in an extension.
-/
import Canon.Lemmas.ComplementaryLemmas.TwistedAction.Families
import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit

/-!
# Sections of the families with labels

A choice of labels in an extension `π : E → Γ` for all maps between families of elements of `Γ`,
compatible with composition, is a splitting of the extension: the label of `γ` is the difference of
the labels of the two maps from the family `(γ)` to the empty family.

## Main result

* `ComplementaryLemmas.TwistedAction.exists_splitting_of_section`
-/

open CategoryTheory Simplicial Opposite InfinityCat InfinityCat.MonoidNerve SSet

noncomputable section

namespace ComplementaryLemmas.TwistedAction

variable {E Γ : Type} [Group E] [Group Γ] {π : E →* Γ}

/-- A family of `n` elements. -/
abbrev family {n : ℕ} (a : Fin n → Γ) : (barFunctor Γ).Elements :=
  (barFunctor Γ).elementsMk (op (DeltaN.of fun _ => ⦋n⦌)) a

/-- The morphism of families given by a map of the simplex category. -/
def face {m n : ℕ} {a : Fin n → Γ} {b : Fin m → Γ} (φ : ⦋m⦌ ⟶ ⦋n⦌)
    (h : barMap φ.toOrderHom a = b) : family a ⟶ family b :=
  ⟨Quiver.Hom.op (show DeltaN.of.{0} (fun _ : Fin 1 => ⦋m⦌) ⟶ DeltaN.of fun _ => ⦋n⦌ from
    fun _ => φ), h⟩

theorem face_comp {l m n : ℕ} {a : Fin n → Γ} {b : Fin m → Γ} {c : Fin l → Γ} {φ : ⦋m⦌ ⟶ ⦋n⦌}
    {ψ : ⦋l⦌ ⟶ ⦋m⦌} {χ : ⦋l⦌ ⟶ ⦋n⦌} (h : barMap φ.toOrderHom a = b)
    (h' : barMap ψ.toOrderHom b = c) (h'' : barMap χ.toOrderHom a = c) (e : ψ ≫ φ = χ) :
    face φ h ≫ face ψ h' = face χ h'' :=
  Subtype.ext (congrArg Quiver.Hom.op (funext fun _ => e))

/-- The morphism to the empty family given by a vertex. -/
def vertex {n : ℕ} (a : Fin n → Γ) (i : Fin (n + 1)) : family a ⟶ family (Fin.elim0 : Fin 0 → Γ) :=
  face (SimplexCategory.const ⦋0⦌ ⦋n⦌ i) (funext fun j => j.elim0)

theorem tail_vertex {n : ℕ} (a : Fin n → Γ) (i : Fin (n + 1)) :
    tail (vertex a i) = segProd a i n :=
  rfl

section

variable (ℓ : ∀ {x y : (barFunctor Γ).Elements}, (x ⟶ y) → E)
  (hcomp : ∀ {x y z : (barFunctor Γ).Elements} (f : x ⟶ y) (g : y ⟶ z), ℓ (f ≫ g) = ℓ g * ℓ f)

/-- The label of a group element, as the difference of the two vertices of a family of one. -/
def difference (γ : Γ) : E :=
  ℓ (vertex (fun _ : Fin 1 => γ) 0) * (ℓ (vertex (fun _ : Fin 1 => γ) 1))⁻¹

include hcomp in
theorem difference_segProd {n : ℕ} (a : Fin n → Γ) {i j : Fin (n + 1)} (h : i ≤ j) :
    difference ℓ (segProd a i j) = ℓ (vertex a i) * (ℓ (vertex a j))⁻¹ := by
  let φ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i j h
  have hφ : barMap φ.toOrderHom a = fun _ : Fin 1 => segProd a i j := by
    funext k
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl
  have h₀ : vertex a i = face φ hφ ≫ vertex _ 0 :=
    (face_comp _ _ _ (by ext x; rfl)).symm
  have h₁ : vertex a j = face φ hφ ≫ vertex _ 1 :=
    (face_comp _ _ _ (by ext x; rfl)).symm
  rw [h₀, h₁, hcomp, hcomp, mul_inv_rev, mul_assoc, mul_inv_cancel_left, difference]

include hcomp in
/-- Labels of all morphisms of families over the elements that act split the extension. -/
theorem exists_splitting (hℓ : ∀ {x y : (barFunctor Γ).Elements} (f : x ⟶ y), π (ℓ f) = tail f) :
    ∃ σ : Γ →* E, π.comp σ = MonoidHom.id Γ := by
  refine ⟨MonoidHom.mk' (difference ℓ) fun γ δ => ?_, MonoidHom.ext fun γ => ?_⟩
  · have h₁ := difference_segProd ℓ hcomp ![γ, δ] (i := 0) (j := 1) (by decide)
    have h₂ := difference_segProd ℓ hcomp ![γ, δ] (i := 1) (j := 2) (by decide)
    have h₃ := difference_segProd ℓ hcomp ![γ, δ] (i := 0) (j := 2) (by decide)
    have e₁ : segProd ![γ, δ] 0 1 = γ := segProd_succ ![γ, δ] 0 Nat.two_pos
    have e₂ : segProd ![γ, δ] 1 2 = δ := segProd_succ ![γ, δ] 1 Nat.one_lt_two
    have e₃ : segProd ![γ, δ] 0 2 = γ * δ := by
      rw [← segProd_mul _ (Nat.zero_le 1) (Nat.le_succ 1), e₁, e₂]
    refine (congrArg (difference ℓ) e₃.symm).trans (h₃.trans ?_)
    refine Eq.trans ?_ (congrArg₂ (· * ·) ((congrArg (difference ℓ) e₁).symm.trans h₁)
      ((congrArg (difference ℓ) e₂).symm.trans h₂)).symm
    rw [mul_assoc, inv_mul_cancel_left]
  · change π (_ * _⁻¹) = γ
    rw [map_mul, map_inv, hℓ, hℓ, tail_vertex, tail_vertex]
    refine (congrArg₂ (· * ·⁻¹) (segProd_succ (fun _ : Fin 1 => γ) 0 Nat.one_pos)
      (segProd_self _ 1)).trans ?_
    rw [inv_one, mul_one]

end

/-- A section of the families with labels splits the extension. -/
theorem exists_splitting_of_section (s : nerve (barFunctor Γ).Elements ⟶ nerve (Family π))
    (hs : s ≫ nerveMap (forgetLabels π) = 𝟙 _) : ∃ σ : Γ →* E, π.comp σ = MonoidHom.id Γ := by
  have hF := nerveMap_functorOfNerveMap s
  generalize functorOfNerveMap s = F at hF
  subst hF
  have h : F ⋙ forgetLabels π = 𝟭 _ := NerveCone.nerveMap_injective hs
  refine exists_splitting (π := π) (fun {x y} f => (F.map f).label)
    (fun f g => congrArg Family.Hom.label (F.map_comp f g)) fun f => ?_
  refine (F.map f).map_label.trans ((congrArg tail (Functor.congr_hom h f)).trans ?_)
  rw [tail_comp, tail_comp, tail_eqToHom, tail_eqToHom, mul_one, one_mul]
  rfl

end ComplementaryLemmas.TwistedAction
