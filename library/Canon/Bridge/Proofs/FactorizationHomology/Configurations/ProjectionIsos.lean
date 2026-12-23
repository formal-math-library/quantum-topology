/-
The projections of two and three planes, in given variables.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Configurations.Split
import Canon.Bridge.Proofs.FactorizationHomology.RoundMotions.Picks

/-!
# Projections in given variables

Let the values of one, two and three planes have variables in which the multiplication is the
tensor product, the products of two of three planes keep the third, and the units on the two sides
keep the plane. If every projection is a functor of its variable, it is that variable: the bases
of the generators followed by projections are projections, identities, or two chosen planes
multiplied.

## Main results

* `unitLeftMap_comp_projectHom`, `mulLeftMap_comp_projectHom_zero` and the others: composites of
  generators with projections.
* `nonempty_projIso_two`, `nonempty_projIso_three`: the projections are the variables.
-/

universe u v u' vE uE

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open Disk2Op

theorem complexMap_strips_id {m n : ℕ} (index : Fin m → Fin n) (a : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y) {i : Fin m}
    (ha : a i = IncreasingMap.id) : complexMap (strips index a h) i = id := funext fun z => by
  rw [complexMap_strips, ha]
  exact Complex.re_add_im z

/-- A plane kept by the identity, read after the projection to it. -/
theorem strips_comp_planeProj {m n : ℕ} (index : Fin m → Fin n) (a : Fin m → IncreasingMap)
    (h : ∀ i i', i < i' → index i = index i' → ∀ x y, a i x ≠ a i' y) {i : Fin m} {j : Fin n}
    (hi : index i = j) (ha : a i = IncreasingMap.id) (hj : ∀ i', i' ≠ i → index i' ≠ j) :
    (strips index a h).toHom.{u} ≫ planeProj j = planeProj i :=
  toHom_comp_planeProj _ hi (complexMap_strips_id index a h ha) hj

theorem unitLeftMap_comp_projectHom :
    unitLeftMap.toHom.{u} ≫ projectHom (1 : Fin 2) = 𝟙 (planes 1) :=
  (strips_comp_planeProj _ _ _ (i := 0) rfl rfl fun i hi =>
    absurd (Subsingleton.elim (α := Fin 1) i 0) hi).trans planeProj_zero

theorem unitRightMap_comp_projectHom :
    unitRightMap.toHom.{u} ≫ projectHom (0 : Fin 2) = 𝟙 (planes 1) :=
  (strips_comp_planeProj _ _ _ (i := 0) rfl rfl fun i hi =>
    absurd (Subsingleton.elim (α := Fin 1) i 0) hi).trans planeProj_zero

theorem mulLeftMap_comp_projectHom_one :
    mulLeftMap.toHom.{u} ≫ projectHom (1 : Fin 2) = projectHom (2 : Fin 3) :=
  strips_comp_planeProj _ _ _ (i := 2) rfl rfl (by decide)

theorem mulRightMap_comp_projectHom_zero :
    mulRightMap.toHom.{u} ≫ projectHom (0 : Fin 2) = projectHom (0 : Fin 3) :=
  strips_comp_planeProj _ _ _ (i := 0) rfl rfl (by decide)

theorem mulLeftMap_comp_projectHom_zero :
    mulLeftMap.toHom.{u} ≫ projectHom (0 : Fin 2) = pick ![(0 : Fin 3), 1] ≫ mulMap.toHom := by
  refine toHom_comp_planeProj_eq_pick _ _ (by decide) (fun a => ?_) (by decide) fun a => ?_ <;>
    fin_cases a <;> rfl

theorem pick_comp_projectHom {m n : ℕ} {σ : Fin n → Fin m} (hσ : Function.Injective σ)
    (i : Fin n) : pick.{u} σ ≫ projectHom i = projectHom (σ i) :=
  pick_comp σ _ hσ (Function.injective_of_subsingleton _)

variable {hC : ContinuousComp (Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false))}
  {P : Fam (Surface.forget.{u} false) (Surface.continuous_comp.{u} false) → Prop}
  {F : DiskFunctor.{v, u'} hC P} {hP : ∀ n, P (planes.{u} n)}
  {E : Type uE} [Category.{vE} E]
  (u : F.obj (planesObj hP 1) ⥤ E)

/-- The comparison for a composite of morphisms of planes, after the functor of one plane. -/
def planesReadComp {l m : ℕ} (f : planes.{u} l ⟶ planes.{u} m)
    (g : planes.{u} m ⟶ planes.{u} 1) {h : planes.{u} l ⟶ planes.{u} 1} (w : f ≫ g = h) :
    planesMap F hP h ⋙ u ≅ planesMap F hP f ⋙ planesMap F hP g ⋙ u :=
  Functor.isoWhiskerRight (F.mapComp (D := planesObj hP l) (D' := planesObj hP m)
    (D'' := planesObj hP 1) f g h w) u ≪≫ Functor.associator _ _ _

variable [u.IsEquivalence] (w₂ : F.obj (planesObj hP 2) ⥤ (Fin 2 → E))
  (w₃ : F.obj (planesObj hP 3) ⥤ (Fin 3 → E))

/-- A generator that keeps the one plane shows that the projection after it is the variable. -/
theorem nonempty_iso_id_of_unit {f : planes.{u} 1 ⟶ planes.{u} 2} {j : Fin 2}
    (hf : f ≫ projectHom j = 𝟙 (planes 1)) (e : planesMap F hP f ⋙ w₂ ⋙ Pi.eval _ j ≅ u)
    {G : E ⥤ E} (g : planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j ⋙ G) :
    Nonempty (G ≅ 𝟭 E) := by
  have a : u ⋙ G ≅ u ⋙ 𝟭 E :=
    Functor.isoWhiskerRight e.symm G ≪≫
      Functor.associator (planesMap F hP f) (w₂ ⋙ Pi.eval _ j) G ≪≫
      Functor.isoWhiskerLeft (planesMap F hP f) (Functor.associator w₂ (Pi.eval _ j) G ≪≫ g.symm)
        ≪≫ (planesReadComp u f (projectHom j) hf).symm ≪≫
      Functor.isoWhiskerRight (F.mapId (planesObj hP 1)) u
  exact ⟨((Functor.whiskeringLeft _ _ E).obj u).preimageIso a⟩

/-- The projections of two planes are the variables. -/
theorem nonempty_projIso_two
    (hfac : ∀ j, ∃ G : E ⥤ E,
      Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j ⋙ G))
    (unitLeft₁ : planesMap F hP unitLeftMap.toHom ⋙ w₂ ⋙ Pi.eval _ 1 ≅ u)
    (unitRight₀ : planesMap F hP unitRightMap.toHom ⋙ w₂ ⋙ Pi.eval _ 0 ≅ u) (j : Fin 2) :
    Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j) := by
  obtain ⟨G, ⟨g⟩⟩ := hfac j
  have key : Nonempty (G ≅ 𝟭 E) := by
    fin_cases j
    · exact nonempty_iso_id_of_unit u w₂ unitRightMap_comp_projectHom unitRight₀ g
    · exact nonempty_iso_id_of_unit u w₂ unitLeftMap_comp_projectHom unitLeft₁ g
  obtain ⟨e⟩ := key
  exact ⟨g ≪≫ Functor.isoWhiskerLeft w₂ (Functor.isoWhiskerLeft _ e ≪≫ Functor.rightUnitor _)⟩

variable [MonoidalCategory E]

/-- The two other variables at the unit. -/
abbrev middleInsert : E ⥤ (Fin 3 → E) :=
  Functor.pi' (Fin.cases ((Functor.const E).obj (𝟙_ E))
    (Fin.cases (𝟭 E) fun _ => (Functor.const E).obj (𝟙_ E)))

/-- A product with an endofunctor on the middle variable that is the product has none. -/
theorem nonempty_iso_id_of_tensor {G : E ⥤ E}
    (a : Functor.prod' (Pi.eval (fun _ : Fin 3 => E) 0) (Pi.eval (fun _ : Fin 3 => E) 1) ⋙ tensor E
      ≅ Functor.prod' (Pi.eval (fun _ : Fin 3 => E) 0) (Pi.eval (fun _ : Fin 3 => E) 1 ⋙ G) ⋙
        tensor E) : Nonempty (G ≅ 𝟭 E) :=
  ⟨(leftUnitorNatIso G).symm ≪≫ (Functor.isoWhiskerLeft middleInsert a).symm ≪≫
    leftUnitorNatIso (𝟭 E)⟩
  where
  /-- The unit tensored with the values of an endofunctor. -/
  leftUnitorNatIso (G : E ⥤ E) :
      middleInsert ⋙ Functor.prod' (Pi.eval (fun _ : Fin 3 => E) 0)
        (Pi.eval (fun _ : Fin 3 => E) 1 ⋙ G) ⋙ tensor E ≅ G :=
    NatIso.ofComponents (fun x => λ_ (G.obj x)) fun f => by
      show ((𝟙 (𝟙_ E)) ⊗ₘ G.map f) ≫ _ = _
      rw [id_tensorHom]
      exact leftUnitor_naturality (G.map f)

omit [u.IsEquivalence] in
/-- Two picked planes multiplied, in the variables. -/
theorem nonempty_pickTensor (mul : planesMap F hP mulMap.toHom ⋙ u ≅ w₂ ⋙ tensorPair E)
    (h₂ : ∀ j, Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j))
    {σ : Fin 2 → Fin 3} (hσ : Function.Injective σ) {G₀ G₁ : (Fin 3 → E) ⥤ E}
    (g₀ : planesMap F hP (projectHom (σ 0)) ⋙ u ≅ w₃ ⋙ G₀)
    (g₁ : planesMap F hP (projectHom (σ 1)) ⋙ u ≅ w₃ ⋙ G₁) :
    Nonempty (planesMap F hP (pick σ ≫ mulMap.toHom) ⋙ u ≅
      w₃ ⋙ Functor.prod' G₀ G₁ ⋙ tensor E) := by
  obtain ⟨p₀⟩ := h₂ 0
  obtain ⟨p₁⟩ := h₂ 1
  let c₀ : planesMap F hP (pick σ) ⋙ w₂ ⋙ Pi.eval _ 0 ≅ w₃ ⋙ G₀ :=
    Functor.isoWhiskerLeft _ p₀.symm ≪≫
      (planesReadComp u (pick σ) (projectHom 0) (pick_comp_projectHom hσ 0)).symm ≪≫ g₀
  let c₁ : planesMap F hP (pick σ) ⋙ w₂ ⋙ Pi.eval _ 1 ≅ w₃ ⋙ G₁ :=
    Functor.isoWhiskerLeft _ p₁.symm ≪≫
      (planesReadComp u (pick σ) (projectHom 1) (pick_comp_projectHom hσ 1)).symm ≪≫ g₁
  exact ⟨planesReadComp u (pick σ) mulMap.toHom rfl ≪≫ Functor.isoWhiskerLeft _ mul ≪≫
    NatIso.ofComponents (fun y => c₀.app y ⊗ᵢ c₁.app y) fun f =>
      (tensorHom_comp_tensorHom _ _ _ _).trans ((congrArg₂ (fun p q => p ⊗ₘ q)
        (c₀.hom.naturality f) (c₁.hom.naturality f)).trans (tensorHom_comp_tensorHom _ _ _ _).symm)⟩

omit [u.IsEquivalence] in
/-- **The projections of three planes are the variables.** -/
theorem nonempty_projIso_three [w₃.IsEquivalence]
    (hfac : ∃ G : E ⥤ E,
      Nonempty (planesMap F hP (projectHom (1 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 1 ⋙ G))
    (h₂ : ∀ j, Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₂ ⋙ Pi.eval _ j))
    (mul : planesMap F hP mulMap.toHom ⋙ u ≅ w₂ ⋙ tensorPair E)
    (left₀ : planesMap F hP mulLeftMap.toHom ⋙ w₂ ⋙ Pi.eval _ 0 ≅
      w₃ ⋙ Functor.prod' (Pi.eval _ 0) (Pi.eval _ 1) ⋙ tensor E)
    (left₁ : planesMap F hP mulLeftMap.toHom ⋙ w₂ ⋙ Pi.eval _ 1 ≅ w₃ ⋙ Pi.eval _ 2)
    (right₀ : planesMap F hP mulRightMap.toHom ⋙ w₂ ⋙ Pi.eval _ 0 ≅ w₃ ⋙ Pi.eval _ 0)
    (j : Fin 3) : Nonempty (planesMap F hP (projectHom j) ⋙ u ≅ w₃ ⋙ Pi.eval _ j) := by
  obtain ⟨p₀⟩ := h₂ 0
  obtain ⟨p₁⟩ := h₂ 1
  let q₀ : planesMap F hP (projectHom (0 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 0 :=
    planesReadComp u mulRightMap.toHom (projectHom 0) mulRightMap_comp_projectHom_zero ≪≫
      Functor.isoWhiskerLeft _ p₀ ≪≫ right₀
  let q₂ : planesMap F hP (projectHom (2 : Fin 3)) ⋙ u ≅ w₃ ⋙ Pi.eval _ 2 :=
    planesReadComp u mulLeftMap.toHom (projectHom 1) mulLeftMap_comp_projectHom_one ≪≫
      Functor.isoWhiskerLeft _ p₁ ≪≫ left₁
  fin_cases j
  · exact ⟨q₀⟩
  · obtain ⟨G, ⟨g⟩⟩ := hfac
    obtain ⟨c⟩ := nonempty_pickTensor u w₂ w₃ mul h₂ (σ := ![0, 1]) (by decide)
      (G₀ := Pi.eval _ 0) (G₁ := Pi.eval _ 1 ⋙ G) q₀ g
    let a := left₀.symm ≪≫ Functor.isoWhiskerLeft _ p₀.symm ≪≫
      (planesReadComp u mulLeftMap.toHom (projectHom 0) mulLeftMap_comp_projectHom_zero).symm ≪≫ c
    obtain ⟨e⟩ := nonempty_iso_id_of_tensor (((Functor.whiskeringLeft _ _ E).obj w₃).preimageIso a)
    exact ⟨g ≪≫ Functor.isoWhiskerLeft w₃ (Functor.isoWhiskerLeft _ e ≪≫ Functor.rightUnitor _)⟩
  · exact ⟨q₂⟩

end FactorizationHomology.Bridge

end
