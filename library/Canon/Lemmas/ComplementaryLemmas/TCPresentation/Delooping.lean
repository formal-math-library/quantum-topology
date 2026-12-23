import Canon.Lemmas.HigherCat.DeloopGammaHoCat
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.TensorCat.TC.Presentation

/-!
# Families of monoidal products in a commutative monoid with one object

A commutative monoid `M` is a symmetric monoidal category with one object, whose arrows are the
elements of `M`. In its `Γ`-object `HigherCat.deloopGamma` the product of arrows is the sum and
the braiding is the identity. So labelled arrows form a family of monoidal products, in the sense
of `TensorCat.IsSymmetricTensorFamily`, as soon as every third element is the sum of the first
two; and when `M` is a group, exactly when this holds up to one family of identifications.

## Main results

* `ComplementaryLemmas.TCPresentation.isSymmetricTensorFamily_of_add`: sums of elements form a family.
* `ComplementaryLemmas.TCPresentation.isSymmetricTensorFamily_iff_exists`: the families in a commutative
  group.
* `ComplementaryLemmas.TCPresentation.not_isSymmetricTensorFamily_int`: for the integers `1`, `2` and `4`
  form none, neither as labelled arrows nor as the arrows of an exchange.
-/

namespace ComplementaryLemmas.TCPresentation

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace HigherCat.deloopGamma TensorCat

universe w

/-- The push-forward of a pair along the morphism from `⟨2⟩` to `⟨1⟩` that gives the monoidal
product is the sum of its entries. -/
theorem gammaPush_fold_eq_add {M : Type w} [AddCommMonoid M] (x : Fin 2 → M) (j : Fin 1) :
    gammaPush foldMorphism.hom.toFun x j = x 0 + x 1 := by
  obtain rfl : j = 0 := Subsingleton.elim _ _
  simp [gammaPush, Fin.sum_univ_two, foldMorphism]

section Monoid

variable {M : Type w} [AddCommMonoid M] {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
  {F G K : T → ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}

/-- In the `Γ`-object of a commutative monoid with one object, labelled arrows form a family of
monoidal products if every third element is the sum of the first two. -/
theorem isSymmetricTensorFamily_of_add
    (h : ∀ {τ τ' : T} (s : S τ τ'),
      homEquiv M 1 _ _ (Km s) 0 = homEquiv M 1 _ _ (Fm s) 0 + homEquiv M 1 _ _ (Gm s) 0)
    (h' : ∀ β : B,
      homEquiv M 1 _ _ (Kb β) 0 = homEquiv M 1 _ _ (Fb β) 0 + homEquiv M 1 _ _ (Gb β) 0) :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) l r F G K Fm Gm Km
      Fb Gb Kb := by
  let p := hoCat.mk (point M 2)
  have hiso : ∀ q q' : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)),
      ∃ e : q ≅ q', hoTuple e.hom = 0 := fun q q' => by
    obtain ⟨x, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨y, rfl⟩ := hoCat.mk_bijective.2 q'
    obtain rfl : x = y := (instUniqueObj M 1).instSubsingleton.elim x y
    exact ⟨Iso.refl _, hoTuple_id _⟩
  choose e he using hiso
  refine ⟨isSymmetricMonoidal_deloopGamma M, fun _ => p, fun τ => e _ _, fun τ => e _ _,
    fun τ => e _ _, fun {τ τ'} s => ?_, fun β => ?_⟩
  · obtain ⟨u, hu⟩ := exists_hoTuple_eq p p
      ![homEquiv M 1 _ _ (Fm s) 0, homEquiv M 1 _ _ (Gm s) 0]
    refine ⟨u, hoTuple_injective (funext fun j => ?_), hoTuple_injective (funext fun j => ?_),
      hoTuple_injective (funext fun j => ?_)⟩
    all_goals
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [hoTuple_comp, hoTuple_map, hoTuple_homMk, gammaPush_segalMorphism,
        gammaPush_fold_eq_add, hu, he, h]
  · obtain ⟨u, hu⟩ := exists_hoTuple_eq
      ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map swapMorphism)).obj p) p
      ![homEquiv M 1 _ _ (Fb β) 0, homEquiv M 1 _ _ (Gb β) 0]
    refine ⟨u, hoTuple_injective (funext fun j => ?_), hoTuple_injective (funext fun j => ?_),
      hoTuple_injective (funext fun j => ?_)⟩
    all_goals
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp [hoTuple_comp, hoTuple_map, hoTuple_homMk, hoTuple_eqToHom, gammaPush_segalMorphism,
        gammaPush_fold_eq_add, hu, he, h']

end Monoid

section Group

variable {M : Type w} [AddCommGroup M] {T : Type*} {S : T → T → Type*} {B : Type*} {l r : B → T}
  {F G K : T → ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
  {Gm : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
  {Km : ∀ {τ τ' : T}, S τ τ' →
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
  {Fb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
  {Gb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
  {Kb : ∀ β : B,
    (((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}

/-- In the `Γ`-object of a commutative group with one object, labelled arrows form a family of
monoidal products exactly when there is one family of identifications `d` up to which every third
element is the sum of the first two, for the labelled arrows and for those of the exchanges. -/
theorem isSymmetricTensorFamily_iff_exists :
    IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of M)) l r F G K Fm Gm Km
        Fb Gb Kb ↔
      ∃ d : T → M,
        (∀ {τ τ' : T} (s : S τ τ'), d τ + homEquiv M 1 _ _ (Fm s) 0 + homEquiv M 1 _ _ (Gm s) 0 =
          homEquiv M 1 _ _ (Km s) 0 + d τ') ∧
        ∀ β : B, d (l β) + homEquiv M 1 _ _ (Fb β) 0 + homEquiv M 1 _ _ (Gb β) 0 =
          homEquiv M 1 _ _ (Kb β) 0 + d (r β) := by
  constructor
  · rintro ⟨-, t, a, b, c, h, h'⟩
    refine ⟨fun τ => hoTuple (a τ).hom 0 + hoTuple (b τ).hom 0 - hoTuple (c τ).hom 0,
      fun {τ τ'} s => ?_, fun β => ?_⟩
    · obtain ⟨u, h₁, h₂, h₃⟩ := h s
      have e₁ := congrFun (congrArg hoTuple h₁) 0
      have e₂ := congrFun (congrArg hoTuple h₂) 0
      have e₃ := congrFun (congrArg hoTuple h₃) 0
      simp only [hoTuple_comp, hoTuple_map, hoTuple_homMk, Pi.add_apply, gammaPush_segalMorphism,
        gammaPush_fold_eq_add] at e₁ e₂ e₃
      beta_reduce
      linear_combination (norm := abel) e₃ - e₁ - e₂
    · obtain ⟨u, h₁, h₂, h₃⟩ := h' β
      have e₁ := congrFun (congrArg hoTuple h₁) 0
      have e₂ := congrFun (congrArg hoTuple h₂) 0
      have e₃ := congrFun (congrArg hoTuple h₃) 0
      simp only [hoTuple_comp, hoTuple_map, hoTuple_homMk, hoTuple_eqToHom, Pi.add_apply,
        Pi.zero_apply, gammaPush_segalMorphism, gammaPush_fold_eq_add] at e₁ e₂ e₃
      beta_reduce
      linear_combination (norm := abel) e₃ - e₁ - e₂
  · rintro ⟨d, h, h'⟩
    let p := hoCat.mk (point M 2)
    choose e he using fun (q q' : hoCat ((deloopGamma.obj (AddCommMonCat.of M)).obj (1 : ℕ)))
      (x : M) => exists_iso_hoTuple_eq q q' fun _ => x
    refine ⟨isSymmetricMonoidal_deloopGamma M, fun _ => p, fun τ => e _ _ (d τ),
      fun τ => e _ _ 0, fun τ => e _ _ 0, fun {τ τ'} s => ?_, fun β => ?_⟩
    · obtain ⟨u, hu⟩ := exists_hoTuple_eq p p
        ![d τ + homEquiv M 1 _ _ (Fm s) 0 - d τ', homEquiv M 1 _ _ (Gm s) 0]
      refine ⟨u, hoTuple_injective (funext fun j => ?_), hoTuple_injective (funext fun j => ?_),
        hoTuple_injective (funext fun j => ?_)⟩
      all_goals obtain rfl : j = 0 := Subsingleton.elim _ _
      all_goals simp only [hoTuple_comp, hoTuple_map, hoTuple_homMk, gammaPush_segalMorphism,
        gammaPush_fold_eq_add, Pi.add_apply, hu, he]
      · simp
      · simp
      · simp
        linear_combination (norm := abel) h s
    · obtain ⟨u, hu⟩ := exists_hoTuple_eq
        ((hoCat.map ((deloopGamma.obj (AddCommMonCat.of M)).map swapMorphism)).obj p) p
        ![homEquiv M 1 _ _ (Fb β) 0 - d (r β), d (l β) + homEquiv M 1 _ _ (Gb β) 0]
      refine ⟨u, hoTuple_injective (funext fun j => ?_), hoTuple_injective (funext fun j => ?_),
        hoTuple_injective (funext fun j => ?_)⟩
      all_goals obtain rfl : j = 0 := Subsingleton.elim _ _
      all_goals simp only [hoTuple_comp, hoTuple_map, hoTuple_homMk, hoTuple_eqToHom,
        gammaPush_segalMorphism, gammaPush_fold_eq_add, Pi.add_apply, hu, he]
      · simp
      · simp
      · simp
        linear_combination (norm := abel) h' β

/-- In the `Γ`-object of the integers with one object the arrows `1`, `2` and `4` form no family of
monoidal products, neither as labelled arrows nor as the arrows of an exchange. -/
theorem not_isSymmetricTensorFamily_int :
    (¬ IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of ℤ))
        (T := PUnit.{1}) (S := fun _ _ => PUnit.{1}) (B := PUnit.{1}) id id
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.point ℤ 1)
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.arrow ℤ 1)
        (fun _ => deloopGamma.arrow ℤ 2) (fun _ => deloopGamma.arrow ℤ 4)
        (fun _ => deloopGamma.arrow ℤ 0) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 0)) ∧
      ¬ IsSymmetricTensorFamily (n := 0) (deloopGamma.obj (AddCommMonCat.of ℤ))
        (T := PUnit.{1}) (S := fun _ _ => PUnit.{1}) (B := PUnit.{1}) id id
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.point ℤ 1)
        (fun _ => deloopGamma.point ℤ 1) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 0) (fun _ => deloopGamma.arrow ℤ 0)
        (fun _ => deloopGamma.arrow ℤ 1) (fun _ => deloopGamma.arrow ℤ 2)
        (fun _ => deloopGamma.arrow ℤ 4) := by
  simp only [isSymmetricTensorFamily_iff_exists, homEquiv_arrow]
  refine ⟨fun ⟨d, h, _⟩ => ?_, fun ⟨d, _, h⟩ => ?_⟩
  · have h1 := h (τ := PUnit.unit) (τ' := PUnit.unit) PUnit.unit
    omega
  · have h1 := h PUnit.unit
    simp only [id] at h1
    omega

end Group

end ComplementaryLemmas.TCPresentation
