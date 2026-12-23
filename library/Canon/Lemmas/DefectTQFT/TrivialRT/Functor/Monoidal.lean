/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.Kernel
import Canon.Lemmas.DefectTQFT.TrivialRT.Functor.PartColourings
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# The monoidal structure of the trivial theory

A functor whose spaces are the images of transfer maps of identities, inside functions on
colourings, and whose maps are the transfer maps is braided monoidal: the product of two vectors
is the product of their functions on pairs of colourings.

## Main results

* `DefectTQFT.exists_braided_of_transfer`: the structure, with the products of functions.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal TensorProduct

noncomputable section

universe u

namespace DefectTQFT

variable {k : Type u} [Field k] {K : TransferMaps k}
  {Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k}
  {ι : ∀ X : DefectObj (trivialRTData k),
    ObjectMarking X.complex → (Z.obj X →ₗ[k] (ObjectColouring X.complex → k))}
  (hK : IsStateSumTransfer K)
  (hmark : ∀ X : DefectObj (trivialRTData k), Nonempty (ObjectMarking X.complex))
  (hinj : ∀ X μ, Function.Injective (ι X μ))
  (hrange : ∀ X μ, LinearMap.range (ι X μ) = LinearMap.range (K X X (𝟙 X) μ μ))
  (hmap : ∀ (X Y : DefectObj (trivialRTData k)) (φ : X ⟶ Y) (μ : ObjectMarking X.complex)
    (ν : ObjectMarking Y.complex) (z : Z.obj X),
    ι Y ν ((Z.map φ).hom z) = K X Y φ μ ν (ι X μ z))

include hmap in
/-- Another marking reads a vector through the identity. -/
theorem apply_marking (X : DefectObj (trivialRTData k)) (μ ν : ObjectMarking X.complex)
    (z : Z.obj X) : K X X (𝟙 X) μ ν (ι X μ z) = ι X ν z :=
  (hmap X X (𝟙 X) μ ν z).symm.trans (by rw [Z.map_id]; rfl)

include hK hmap in
/-- A renumbering carries the functions along it. -/
theorem apply_renameHom {X Y : DefectObj (trivialRTData k)} {f : ℕ → ℕ}
    {hf : Set.InjOn f X.complex.vertices} {hY : Y.complex = X.complex.map f}
    {μ : ObjectMarking X.complex} {ν : ObjectMarking Y.complex} {b : ObjectColouring X.complex}
    {b' : ObjectColouring Y.complex} (hb : AgreeAlong f μ b ν b') (z : Z.obj X) :
    ι Y ν ((Z.map (DefectObj.renameHom f hf hY)).hom z) b' = ι X μ z b :=
  (congrFun (hmap X Y _ μ ν z) b').trans
    ((hK.map_renameHom X Y f hf hY μ ν b b' hb _).trans
      (congrFun (apply_marking hmap X μ μ z) b))

/-- A function on a finite set as a combination of the functions that are one at a point. -/
theorem apply_eq_sum_single {α : Type*} {M : Type*} [AddCommGroup M] [Module k M] [Fintype α]
    [DecidableEq α] (f : (α → k) →ₗ[k] M) (g : α → k) :
    f g = ∑ a, g a • f (Pi.single a 1) :=
  LinearMap.pi_apply_eq_sum_univ f g |>.trans (Finset.sum_congr rfl fun a _ => by
    congr 2; funext x; simp [Pi.single_apply, eq_comm])

include hK hmark hinj hrange hmap in
/-- The space of a disjoint union is the product of the spaces, by products of functions. -/
theorem exists_productIso (X Y : DefectObj (trivialRTData k)) :
    ∃ m : Z.obj X ⊗ Z.obj Y ≅ Z.obj (X.tensor Y),
      ∀ (μ : ObjectMarking X.complex) (ν : ObjectMarking Y.complex)
        (ρ : ObjectMarking (X.tensor Y).complex) (a : ObjectColouring X.complex)
        (b : ObjectColouring Y.complex) (c : ObjectColouring (X.tensor Y).complex),
        RestrictsToParts X Y μ ν ρ a b c → ∀ (z : Z.obj X) (w : Z.obj Y),
          ι (X.tensor Y) ρ (m.hom (z ⊗ₜ w)) c = ι X μ z a * ι Y ν w b := by
  classical
  obtain ⟨μ₀⟩ := hmark X
  obtain ⟨ν₀⟩ := hmark Y
  obtain ⟨ρ₀, e, he⟩ := exists_restrictsToParts μ₀ ν₀
  have hfin : ∀ M : StratifiedComplex (trivialRTLabel k) 1, Finite (ObjectColouring M) :=
    fun M => inferInstance
  have := hfin X.complex
  have := hfin Y.complex
  let := Fintype.ofFinite (ObjectColouring X.complex)
  let := Fintype.ofFinite (ObjectColouring Y.complex)
  have hid : ∀ {μ ν ρ} (e' : ObjectColouring X.complex × ObjectColouring Y.complex ≃
      ObjectColouring (X.tensor Y).complex),
      (∀ a b c, RestrictsToParts X Y μ ν ρ a b c ↔ e' (a, b) = c) → ∀ g h a b,
        K _ _ (𝟙 (X.tensor Y)) ρ₀ ρ (fun c => g (e.symm c).1 * h (e.symm c).2) (e' (a, b)) =
          K X X (𝟙 X) μ₀ μ g a * K Y Y (𝟙 Y) ν₀ ν h b :=
    fun {μ ν ρ} e' he' g h a b => by
    rw [← hK.map_tensor X X Y Y (𝟙 X) (𝟙 Y) μ₀ ν₀ μ ν ρ₀ ρ e e' he he' g h a b,
      DefectObj.tensorMor_id]
  have hmem : ∀ (z : Z.obj X) (w : Z.obj Y),
      (fun c => ι X μ₀ z (e.symm c).1 * ι Y ν₀ w (e.symm c).2) ∈
        LinearMap.range (ι (X.tensor Y) ρ₀) := fun z w => by
    rw [hrange]
    refine ⟨fun c => ι X μ₀ z (e.symm c).1 * ι Y ν₀ w (e.symm c).2, funext fun c => ?_⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective c
    rw [hid e he, apply_marking hmap, apply_marking hmap, Equiv.symm_apply_apply]
  choose m hm using hmem
  have hadd : ∀ (z z' : Z.obj X) (w : Z.obj Y), m (z + z') w = m z w + m z' w := fun z z' w =>
    hinj _ ρ₀ (funext fun c => by simp only [map_add, Pi.add_apply, hm, add_mul])
  have hadd' : ∀ (z : Z.obj X) (w w' : Z.obj Y), m z (w + w') = m z w + m z w' := fun z w w' =>
    hinj _ ρ₀ (funext fun c => by simp only [map_add, Pi.add_apply, hm, mul_add])
  have hsmul : ∀ (t : k) (z : Z.obj X) (w : Z.obj Y), m (t • z) w = t • m z w := fun t z w =>
    hinj _ ρ₀ (funext fun c => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hm, mul_assoc])
  have hsmul' : ∀ (t : k) (z : Z.obj X) (w : Z.obj Y), m z (t • w) = t • m z w := fun t z w =>
    hinj _ ρ₀ (funext fun c => by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, hm]
      ring)
  let M : Z.obj X ⊗ Z.obj Y ⟶ Z.obj (X.tensor Y) :=
    ModuleCat.MonoidalCategory.tensorLift m hadd hsmul hadd' hsmul'
  have hM : ∀ μ ν ρ a b c, RestrictsToParts X Y μ ν ρ a b c → ∀ z w,
      ι (X.tensor Y) ρ (M.hom (z ⊗ₜ w)) c = ι X μ z a * ι Y ν w b := by
    intro μ ν ρ a b c h z w
    obtain ⟨e', he'⟩ := h.exists_equiv
    rw [← (he' a b c).1 h, ← apply_marking hmap _ ρ₀ ρ,
      show M.hom (z ⊗ₜ w) = m z w from rfl, hm, hid e' he', apply_marking hmap,
      apply_marking hmap]
  have hsingle : ∀ (W : DefectObj (trivialRTData k)) (μ : ObjectMarking W.complex)
      (a : ObjectColouring W.complex),
      ∃ z : Z.obj W, ι W μ z = K W W (𝟙 W) μ μ (Pi.single a 1) := fun W μ a =>
    LinearMap.mem_range.1 (hrange W μ ▸ LinearMap.mem_range_self (K W W (𝟙 W) μ μ) _)
  choose r hr using hsingle
  have hsum : ∀ (W : DefectObj (trivialRTData k)) (μ : ObjectMarking W.complex)
      [Fintype (ObjectColouring W.complex)] (z : Z.obj W),
      ∑ a, ι W μ z a • r W μ a = z := fun W μ _ z => hinj W μ (by
    simp only [map_sum, map_smul, hr]
    rw [← apply_eq_sum_single, apply_marking hmap])
  let L : Z.obj (X.tensor Y) →ₗ[k] Z.obj X ⊗[k] Z.obj Y :=
    ∑ p : ObjectColouring X.complex × ObjectColouring Y.complex,
      ((LinearMap.proj (e p)).comp (ι (X.tensor Y) ρ₀)).smulRight (r X μ₀ p.1 ⊗ₜ r Y ν₀ p.2)
  have hL : ∀ x, L x = ∑ p : ObjectColouring X.complex × ObjectColouring Y.complex,
      ι (X.tensor Y) ρ₀ x (e p) • (r X μ₀ p.1 ⊗ₜ r Y ν₀ p.2) := fun x => by
    simp [L, LinearMap.sum_apply]
  refine ⟨⟨M, ModuleCat.ofHom L, ?_, ?_⟩, hM⟩
  · refine ModuleCat.MonoidalCategory.tensor_ext fun z w => ?_
    change L (M.hom (z ⊗ₜ w)) = z ⊗ₜ w
    conv_rhs => rw [← hsum X μ₀ z, ← hsum Y ν₀ w]
    rw [TensorProduct.sum_tmul, hL, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hM _ _ _ _ _ _ ((he a b _).2 rfl), TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, mul_comm (ι Y ν₀ w b)]
  · refine ModuleCat.hom_ext (LinearMap.ext fun x => hinj _ ρ₀ ?_)
    change ι (X.tensor Y) ρ₀ (M.hom (L x)) = ι (X.tensor Y) ρ₀ x
    conv_rhs => rw [← apply_marking hmap _ ρ₀ ρ₀]
    have := hfin (X.tensor Y).complex
    let := Fintype.ofFinite (ObjectColouring (X.tensor Y).complex)
    rw [apply_eq_sum_single, ← e.sum_comp, hL, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [map_smul, map_smul]
    refine congrArg _ (funext fun c => ?_)
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective c
    rw [hM _ _ _ _ _ _ ((he a b _).2 rfl), hr, hr, ← hid e he]
    refine congrFun (congrArg _ (funext fun c => ?_)) _
    obtain ⟨⟨a', b'⟩, rfl⟩ := e.surjective c
    simp only [Equiv.symm_apply_apply, Pi.single_apply, e.injective.eq_iff, Prod.ext_iff,
      ite_mul, one_mul, zero_mul, ite_and]

/-- The empty surface has one colouring. -/
theorem subsingleton_objectColouring_empty :
    Subsingleton (ObjectColouring (DefectObj.empty (trivialRTData k)).complex) :=
  ⟨fun _ _ => Prod.ext (funext fun s => absurd s.label_eq (Option.some_ne_none _).symm)
    (funext fun s => absurd s.label_eq (Option.some_ne_none _).symm)⟩

/-- A colouring of the empty surface. -/
theorem nonempty_objectColouring_empty :
    Nonempty (ObjectColouring (DefectObj.empty (trivialRTData k)).complex) :=
  ⟨(fun s => absurd s.label_eq (Option.some_ne_none _).symm,
    fun s => absurd s.label_eq (Option.some_ne_none _).symm)⟩

/-- Whatever the renumbering, the empty surface agrees with every surface. -/
theorem agreeAlong_empty {P : StratifiedComplex (trivialRTLabel k) 1} (f : ℕ → ℕ)
    (m : ObjectMarking (DefectObj.empty (trivialRTData k)).complex)
    (a : ObjectColouring (DefectObj.empty (trivialRTData k)).complex) (π : ObjectMarking P)
    (d : ObjectColouring P) : AgreeAlong f m a π d :=
  ⟨fun s => absurd s.label_eq (Option.some_ne_none _).symm,
    fun s => absurd s.label_eq (Option.some_ne_none _).symm⟩

include hK hmark hinj hrange hmap in
/-- The space of the empty surface is the field. -/
theorem exists_unitIso :
    ∃ e : 𝟙_ (ModuleCat.{u} k) ≅ Z.obj (𝟙_ (DefectObj (trivialRTData k))),
      ∀ (m : ObjectMarking (DefectObj.empty (trivialRTData k)).complex) (c) (t : k),
        ι _ m (e.hom t) c = t := by
  obtain ⟨m₀⟩ := hmark (DefectObj.empty (trivialRTData k))
  obtain ⟨c₀⟩ := nonempty_objectColouring_empty (k := k)
  have := subsingleton_objectColouring_empty (k := k)
  have hx : ∀ t : k, ∃ x, ι _ m₀ x = fun _ => t := fun t => by
    have h : (fun _ => t) ∈ LinearMap.range (ι (DefectObj.empty (trivialRTData k)) m₀) := by
      rw [hrange]
      exact ⟨fun _ => t, hK.map_id_empty m₀ m₀ _⟩
    exact h
  let L : Z.obj (DefectObj.empty (trivialRTData k)) →ₗ[k] k :=
    (LinearMap.proj c₀).comp (ι _ m₀)
  have hbij : Function.Bijective L := by
    refine ⟨fun x y h => hinj _ m₀ (funext fun c => ?_), fun t => ?_⟩
    · obtain rfl := Subsingleton.elim c c₀
      exact h
    · obtain ⟨x, hx⟩ := hx t
      exact ⟨x, congrFun hx c₀⟩
  refine ⟨(LinearEquiv.ofBijective L hbij).symm.toModuleIso, fun m c t => ?_⟩
  obtain rfl := Subsingleton.elim c c₀
  rw [← apply_marking hmap _ m₀ m, hK.map_id_empty]
  exact (LinearEquiv.ofBijective L hbij).apply_symm_apply t

include hK hmark hinj hrange hmap in
/-- **The trivial theory is braided monoidal**, with the products of functions. -/
theorem exists_braided_of_transfer :
    ∃ _ : Z.Braided,
      (∀ (m : ObjectMarking (DefectObj.empty (trivialRTData k)).complex) (c),
        ι _ m ((ε Z).hom 1) c = 1) ∧
      ∀ (X Y : DefectObj (trivialRTData k)) (μ : ObjectMarking X.complex)
        (ν : ObjectMarking Y.complex) (ρ : ObjectMarking (X.tensor Y).complex)
        (a : ObjectColouring X.complex) (b : ObjectColouring Y.complex)
        (c : ObjectColouring (X.tensor Y).complex),
        RestrictsToParts X Y μ ν ρ a b c →
        ∀ (y : Z.obj X) (z : Z.obj Y),
          ι (X.tensor Y) ρ ((Functor.LaxMonoidal.μ Z X Y).hom (y ⊗ₜ z)) c =
            ι X μ y a * ι Y ν z b := by
  obtain ⟨e₀, he₀⟩ := exists_unitIso hK hmark hinj hrange hmap
  choose m hm using exists_productIso hK hmark hinj hrange hmap
  let μ₀ := fun X => (hmark X).some
  have hext : ∀ {X Y : DefectObj (trivialRTData k)} (μ : ObjectMarking X.complex)
      (ν : ObjectMarking Y.complex) (x y : Z.obj (X.tensor Y)),
      (∀ ρ a b c, RestrictsToParts X Y μ ν ρ a b c →
        ι (X.tensor Y) ρ x c = ι (X.tensor Y) ρ y c) → x = y := fun μ ν x y h => by
    obtain ⟨ρ, e, he⟩ := exists_restrictsToParts μ ν
    refine hinj _ ρ (funext fun c => ?_)
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective c
    exact h ρ a b _ ((he a b _).2 rfl)
  have hfun : ∀ {X X' Y Y' : DefectObj (trivialRTData k)} (φ : X ⟶ Y) (ψ : X' ⟶ Y')
      (z : Z.obj X) (w : Z.obj X'), (Z.map (DefectObj.tensorMor φ ψ)).hom ((m X X').hom (z ⊗ₜ w)) =
        (m Y Y').hom ((Z.map φ).hom z ⊗ₜ (Z.map ψ).hom w) := by
    intro X X' Y Y' φ ψ z w
    refine hext (μ₀ Y) (μ₀ Y') _ _ fun σ a b c h => ?_
    obtain ⟨e', he'⟩ := h.exists_equiv
    obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (μ₀ X) (μ₀ X')
    have hg : ι (X.tensor X') ρ ((m X X').hom (z ⊗ₜ w)) =
        fun c => ι X (μ₀ X) z (e.symm c).1 * ι X' (μ₀ X') w (e.symm c).2 := funext fun d =>
      hm X X' _ _ ρ _ _ d ((he _ _ _).2 (e.apply_symm_apply d)) z w
    rw [hm _ _ _ _ _ _ _ _ h, hmap _ _ _ (μ₀ X), hmap _ _ _ (μ₀ X'),
      hmap _ _ _ ρ, hg, ← (he' a b c).1 h]
    exact hK.map_tensor X Y X' Y' φ ψ _ _ _ _ ρ σ e e' he he' _ _ a b
  let core : Z.CoreMonoidal :=
    { εIso := e₀
      μIso := m
      μIso_hom_natural_left := fun {X Y} f X' =>
        ModuleCat.MonoidalCategory.tensor_ext fun z w => by
          refine Eq.trans ?_ (hfun f (𝟙 X') z w).symm
          rw [Z.map_id]
          rfl
      μIso_hom_natural_right := fun {X Y} X' f =>
        ModuleCat.MonoidalCategory.tensor_ext fun z w => by
          refine Eq.trans ?_ (hfun (𝟙 X') f z w).symm
          rw [Z.map_id]
          rfl
      associativity := fun X Y W => ModuleCat.MonoidalCategory.tensor_ext₃' fun x y w => by
        change (Z.map (α_ X Y W).hom).hom
            ((m (X.tensor Y) W).hom ((m X Y).hom (x ⊗ₜ y) ⊗ₜ w)) =
          (m X (Y.tensor W)).hom (x ⊗ₜ (m Y W).hom (y ⊗ₜ w))
        obtain ⟨ρ₂, e₂, he₂⟩ := exists_restrictsToParts (μ₀ Y) (μ₀ W)
        refine hext (μ₀ X) ρ₂ _ _ fun π a d c h => ?_
        obtain ⟨⟨b, b'⟩, rfl⟩ := e₂.surjective d
        have h₂ := (he₂ b b' _).2 rfl
        obtain ⟨ρ₁, e₁, he₁⟩ := exists_restrictsToParts (μ₀ X) (μ₀ Y)
        have h₁ := (he₁ a b _).2 rfl
        obtain ⟨ρ, e, he⟩ := exists_restrictsToParts ρ₁ (μ₀ W)
        have h₀ := (he (e₁ (a, b)) b' _).2 rfl
        have hA : AgreeAlong assocRename ρ (e (e₁ (a, b), b')) π c := by
          refine h₀.agreeAlong (h₁.agreeAlong (h.1.congr fun v _ => ?_)
            ((h₂.1.comp (isPartAlong_tensor_left Y W) h.2).congr fun v _ => ?_))
            ((h₂.2.comp (isPartAlong_tensor_right Y W) h.2).congr fun v _ => ?_) <;> simp
        refine (apply_renameHom hK hmap hA _).trans ?_
        rw [hm _ _ _ _ _ _ _ _ h₀, hm _ _ _ _ _ _ _ _ h₁, hm _ _ _ _ _ _ _ _ h,
          hm _ _ _ _ _ _ _ _ h₂, mul_assoc]
      left_unitality := fun X => ModuleCat.MonoidalCategory.tensor_ext fun t x => by
        change t • x = (Z.map (λ_ X).hom).hom
          ((m (DefectObj.empty _) X).hom (e₀.hom t ⊗ₜ x))
        refine hinj _ (μ₀ X) (funext fun a => ?_)
        obtain ⟨c₀⟩ := nonempty_objectColouring_empty (k := k)
        obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (μ₀ (DefectObj.empty _)) (μ₀ X)
        have h := (he c₀ a _).2 rfl
        refine Eq.trans ?_ (apply_renameHom hK hmap (h.agreeAlong (f := (· / 2))
          (agreeAlong_empty _ _ _ _ _)
          ((agreeAlong_id _ _).congr fun v _ => show v = (2 * v + 1) / 2 by omega)) _).symm
        rw [hm _ _ _ _ _ _ _ _ h, he₀, map_smul]
        rfl
      right_unitality := fun X => ModuleCat.MonoidalCategory.tensor_ext fun x t => by
        change t • x = (Z.map (ρ_ X).hom).hom
          ((m X (DefectObj.empty _)).hom (x ⊗ₜ e₀.hom t))
        refine hinj _ (μ₀ X) (funext fun a => ?_)
        obtain ⟨c₀⟩ := nonempty_objectColouring_empty (k := k)
        obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (μ₀ X) (μ₀ (DefectObj.empty _))
        have h := (he a c₀ _).2 rfl
        refine Eq.trans ?_ (apply_renameHom hK hmap (h.agreeAlong (f := (· / 2))
          ((agreeAlong_id _ _).congr fun v _ => show v = (2 * v) / 2 by omega)
          (agreeAlong_empty _ _ _ _ _)) _).symm
        rw [hm _ _ _ _ _ _ _ _ h, he₀, map_smul, mul_comm]
        rfl }
  let := core.toMonoidal
  refine ⟨{ braided := fun X Y => ModuleCat.MonoidalCategory.tensor_ext fun x y => ?_ },
    fun μ c => he₀ μ c 1, hm⟩
  change (Z.map (β_ X Y).hom).hom ((m X Y).hom (x ⊗ₜ y)) = (m Y X).hom (y ⊗ₜ x)
  refine hext (μ₀ Y) (μ₀ X) _ _ fun σ b a c h => ?_
  obtain ⟨ρ, e, he⟩ := exists_restrictsToParts (μ₀ X) (μ₀ Y)
  have h₀ := (he a b _).2 rfl
  have hA : AgreeAlong swapRename ρ (e (a, b)) σ c :=
    h₀.agreeAlong (h.2.congr fun v _ => by simp) (h.1.congr fun v _ => by simp)
  refine (apply_renameHom hK hmap hA _).trans ?_
  rw [hm _ _ _ _ _ _ _ _ h₀, hm _ _ _ _ _ _ _ _ h, mul_comm]

end DefectTQFT

end
