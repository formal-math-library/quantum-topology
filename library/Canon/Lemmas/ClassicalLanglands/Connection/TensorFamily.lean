import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.ClassicalLanglands.Connection.TensorConnection

/-!
# Tensor products of families of line bundles with connection

Two rigidified families of line bundles with connection over one base have a tensor product, on
the tensor product of the sheaves. It is commutative and associative, and maps of families carry
tensor products to tensor products, so it is unique up to a map over the identity.

## Main results

* `ClassicalLanglands.ConnectionLineBundle.exists_isTensor`: existence.
* `ClassicalLanglands.ConnectionLineBundle.IsTensor.nonempty_hom`: maps of tensor products.
* `ClassicalLanglands.ConnectionLineBundle.IsTensor.comm`, `IsTensor.assoc`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite
  TopologicalSpace DerivedGeometry

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{u}}

/-- A morphism equal to the identity pulls functions back by restriction. -/
theorem res_eq_app_of_eq_id {f : X ⟶ X} (h : f = 𝟙 X) {V : X.Opens} (hle : f ⁻¹ᵁ V ≤ V)
    (r : Γ(X, V)) : X.presheaf.map (homOfLE hle).op r = f.app V r := by
  subst h
  simp only [Scheme.Hom.id_app, CommRingCat.hom_id]
  exact (ConcreteCategory.congr_hom (X.presheaf.map_id (op V)) r)

/-- A morphism equal to a composite pulls functions back in two steps. -/
theorem res_app_app_of_eq_comp {X'' : Scheme.{u}} {f : X' ⟶ X} {f' : X'' ⟶ X'} {h : X'' ⟶ X}
    (e : h = f' ≫ f) {V : X.Opens} (hle : h ⁻¹ᵁ V ≤ f' ⁻¹ᵁ f ⁻¹ᵁ V) (r : Γ(X, V)) :
    X''.presheaf.map (homOfLE hle).op (f'.app (f ⁻¹ᵁ V) (f.app V r)) = h.app V r := by
  subst e
  simp

/-- Pullback along a composite in two steps, on given opens. -/
theorem res_appLE_appLE_of_eq_comp {X'' : Scheme.{u}} {f : X' ⟶ X} {f' : X'' ⟶ X'}
    {h : X'' ⟶ X} (e : h = f' ≫ f) {U : X.Opens} {U' : X'.Opens} {W W' : X''.Opens}
    (h₁ : U' ≤ f ⁻¹ᵁ U) (h₂ : W ≤ f' ⁻¹ᵁ U') (hle : W' ≤ W) (h₃ : W' ≤ h ⁻¹ᵁ U) (r : Γ(X, U)) :
    X''.presheaf.map (homOfLE hle).op (f'.appLE U' W h₂ (f.appLE U U' h₁ r)) =
      h.appLE U W' h₃ r := by
  subst e
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Category.assoc, Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_map]

/-- The generators of the structure sheaf are the units. -/
theorem isGenerator_unit_iff {U : X.Opens} {a : Γ(X, U)} :
    IsGenerator (structureModule X) (U := U) a ↔ IsUnit a := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := (h U le_rfl).2 (1 : Γ(X, U))
    refine IsUnit.of_mul_eq_one b ?_
    have e : (structureModule X).res (le_refl U) a = a := res_self _
    dsimp only at hb
    rw [e] at hb
    rw [mul_comm]
    exact hb
  · intro h V hV
    exact IsUnit.isUnit_iff_mulRight_bijective.1 (h.map (X.presheaf.map (homOfLE hV).op).hom)

end AlgebraicGeometry.Scheme.Modules

namespace ClassicalLanglands.ConnectionLineBundle

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Scheme.Modules

attribute [local instance] sectionsAlgebra

variable {k : Type u} [CommRing k] {A T T' T'' : Over (Spec (CommRingCat.of k))} [GrpObj A]
  {L₁ L₂ L₃ L L' L'' L₁₂ L₂₃ : ConnectionLineBundle A T}

/-- The trivialisation at the identity commutes with restriction. -/
theorem atZero_res (L : ConnectionLineBundle A T) {V W : (A ⊗ T).left.Opens} (h : W ≤ V)
    (s : Γ(L.obj, V)) :
    T.left.presheaf.map (homOfLE ((zeroSection A T).left.preimage_mono h)).op (L.atZero V s) =
      L.atZero W (L.obj.res h s) :=
  res_app_pushforward (zeroSection A T).left L.rigidification h s

/-- The trivialisation at the identity is semilinear. -/
theorem atZero_smul (L : ConnectionLineBundle A T) {V : (A ⊗ T).left.Opens}
    (r : Γ((A ⊗ T).left, V)) (s : Γ(L.obj, V)) :
    L.atZero V (r • s) = (zeroSection A T).left.app V r * L.atZero V s :=
  app_smul_pushforward (zeroSection A T).left L.rigidification r s

/-- The trivialisation at the identity takes generators to units. -/
theorem isUnit_atZero (L : ConnectionLineBundle A T) {V : (A ⊗ T).left.Opens} {e : Γ(L.obj, V)}
    (he : IsGenerator L.obj e) : IsUnit (L.atZero V e) := by
  have := L.isIso_rigidification
  exact isGenerator_unit_iff.1
    (isGenerator_app_of_adjoint_isIso (zeroSection A T).left L.rigidification L.isInvertible he)

/-- A pairing with the properties of `IsTensor` makes a tensor product. -/
theorem isTensor_of_pairing
    {β : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+ Γ(L.obj, V)}
    (hβ : IsGeneratorPairing β)
    (hd : ∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
      (P : vectorFields A U) (s : Γ(L₁.obj, V)) (t : Γ(L₂.obj, V)),
      L.connection.act h P (β V s t) =
        β V (L₁.connection.act h P s) t + β V s (L₂.connection.act h P t))
    (h0 : ∀ (V : (A ⊗ T).left.Opens) (s : Γ(L₁.obj, V)) (t : Γ(L₂.obj, V)),
      L.atZero V (β V s t) = L₁.atZero V s * L₂.atZero V t) :
    IsTensor L₁ L₂ L :=
  ⟨β, fun _ _ i s t => hβ.res i s t,
    fun V a s t => ⟨hβ.smul_left V a s t, hβ.smul_right V a s t⟩,
    fun _ _ _ hs ht => hβ.isGenerator hs ht, hd, h0⟩

/-- The pairing of a tensor product. -/
theorem IsTensor.exists_pairing (h : IsTensor L₁ L₂ L) :
    ∃ β : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+ Γ(L.obj, V),
      IsGeneratorPairing β ∧
      (∀ (U : A.left.Opens) (V : (A ⊗ T).left.Opens) (h : V ≤ (fst A T).left ⁻¹ᵁ U)
        (P : vectorFields A U) (s : Γ(L₁.obj, V)) (t : Γ(L₂.obj, V)),
        L.connection.act h P (β V s t) =
          β V (L₁.connection.act h P s) t + β V s (L₂.connection.act h P t)) ∧
      ∀ (V : (A ⊗ T).left.Opens) (s : Γ(L₁.obj, V)) (t : Γ(L₂.obj, V)),
        L.atZero V (β V s t) = L₁.atZero V s * L₂.atZero V t := by
  obtain ⟨β, hres, hsmul, hfr, hd, h0⟩ := h
  exact ⟨β, ⟨fun i s t => hres _ _ i s t, fun V a s t => (hsmul V a s t).1,
    fun V a s t => (hsmul V a s t).2, fun hs ht => hfr _ _ _ hs ht⟩, hd, h0⟩

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- Two families have a tensor product, on the tensor product of the sheaves. -/
theorem exists_isTensor (L₁ L₂ : ConnectionLineBundle A T) :
    ∃ L : ConnectionLineBundle A T,
      L.obj = Scheme.Modules.tensorObj L₁.obj L₂.obj ∧ IsTensor L₁ L₂ L := by
  let M := Scheme.Modules.tensorObj L₁.obj L₂.obj
  let β : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+ Γ(M, V) := fun V =>
    AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun t => tmul s t) (tmul_add_right s))
      fun s s' => AddMonoidHom.ext fun t => add_tmul_left s s' t
  have hβ : IsGeneratorPairing β := isGeneratorPairing_tmul L₁.obj L₂.obj
  have hM : M.IsInvertible := L₁.isInvertible.tensorObj L₂.isInvertible
  obtain ⟨C, hC⟩ := exists_connectionAlong_of_pairing hβ L₁.isInvertible L₂.isInvertible
    L₁.connection L₂.connection
  let F : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+
      Γ((Scheme.Modules.pushforward (zeroSection A T).left).obj
        (SheafOfModules.unit T.left.ringCatSheaf), V) := fun V =>
    (AddMonoidHom.compHom' (L₂.atZero V)).comp (AddMonoidHom.mul.comp (L₁.atZero V))
  obtain ⟨ρ, hρ⟩ := hβ.exists_hom L₁.isInvertible L₂.isInvertible (F := F)
    (fun {W W'} i s t => by
      change T.left.presheaf.map (homOfLE ((zeroSection A T).left.preimage_mono i)).op
          (L₁.atZero W s * L₂.atZero W t) = L₁.atZero W' _ * L₂.atZero W' _
      rw [map_mul, atZero_res, atZero_res])
    (fun W r s t => by
      change L₁.atZero W (r • s) * L₂.atZero W t =
        (zeroSection A T).left.app W r * (L₁.atZero W s * L₂.atZero W t)
      rw [atZero_smul, _root_.mul_assoc])
    fun W r s t => by
      change L₁.atZero W s * L₂.atZero W (r • t) =
        (zeroSection A T).left.app W r * (L₁.atZero W s * L₂.atZero W t)
      rw [atZero_smul, mul_left_comm]
  have hiso := isIso_adjoint_of_isGenerator (zeroSection A T).left ρ hM fun z => by
    obtain ⟨W, -, e₁, e₂, hz, he₁, he₂⟩ := IsGeneratorPairing.exists_generators L₁.isInvertible
      L₂.isInvertible (W := ⊤) (x := (zeroSection A T).left z) trivial
    refine ⟨W, β W e₁ e₂, hz, hβ.isGenerator he₁ he₂, isGenerator_unit_iff.2 ?_⟩
    rw [show pushApp (zeroSection A T).left ρ W (β W e₁ e₂) =
      L₁.atZero W e₁ * L₂.atZero W e₂ from hρ W e₁ e₂]
    exact (L₁.isUnit_atZero he₁).mul (L₂.isUnit_atZero he₂)
  exact ⟨⟨M, hM, C, ρ, hiso⟩, rfl, isTensor_of_pairing (L := ⟨M, hM, C, ρ, hiso⟩) hβ hC hρ⟩

/-- The tensor product is on the tensor product of the sheaves. -/
theorem IsTensor.nonempty_tensorObj_iso (h : IsTensor L₁ L₂ L) :
    Nonempty (Scheme.Modules.tensorObj L₁.obj L₂.obj ≅ L.obj) := by
  obtain ⟨β, hβ, -, -⟩ := h.exists_pairing
  obtain ⟨φ, hφ⟩ := (isGeneratorPairing_tmul L₁.obj L₂.obj).exists_hom L₁.isInvertible
    L₂.isInvertible (F := β) (fun i s t => hβ.res i s t) hβ.smul_left hβ.smul_right
  have : IsIso φ := isIso_of_locally_bijective φ fun z => by
    obtain ⟨W, -, e₁, e₂, hz, he₁, he₂⟩ := IsGeneratorPairing.exists_generators L₁.isInvertible
      L₂.isInvertible (W := ⊤) (x := z) trivial
    refine ⟨W, hz, fun V hV => (Function.Bijective.of_comp_iff _
      ((isGeneratorPairing_tmul L₁.obj L₂.obj).isGenerator he₁ he₂ V hV)).1 ?_⟩
    convert hβ.isGenerator he₁ he₂ V hV using 1
    funext r
    refine (Scheme.Modules.Hom.app_smul φ r _).trans (congrArg (r • ·) ?_)
    rw [← hφ W e₁ e₂]
    exact ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE hV).op) _
  exact ⟨asIso φ⟩

set_option maxHeartbeats 1000000 in
-- morphisms into a product are slow to unify
/-- The tensor product is commutative. -/
theorem IsTensor.comm (h : IsTensor L₁ L₂ L) : IsTensor L₂ L₁ L := by
  obtain ⟨β, hβ, hd, h0⟩ := h.exists_pairing
  refine isTensor_of_pairing (β := fun V => (β V).flip)
    ⟨fun i s t => hβ.res i t s, fun V r s t => hβ.smul_right V r t s,
      fun V r s t => hβ.smul_left V r t s, fun hs ht => hβ.isGenerator ht hs⟩
    (fun U V h P s t => ?_) fun V s t => ?_
  · rw [AddMonoidHom.flip_apply, hd, add_comm]
    rfl
  · rw [AddMonoidHom.flip_apply, h0, mul_comm]

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- The tensor product is associative. -/
theorem IsTensor.assoc (h₁₂ : IsTensor L₁ L₂ L₁₂) (h : IsTensor L₁₂ L₃ L)
    (h₂₃ : IsTensor L₂ L₃ L₂₃) : IsTensor L₁ L₂₃ L := by
  obtain ⟨α, hα, hαd, hα0⟩ := h₁₂.exists_pairing
  obtain ⟨δ, hδ, hδd, hδ0⟩ := h.exists_pairing
  obtain ⟨γ, hγ, hγd, hγ0⟩ := h₂₃.exists_pairing
  obtain ⟨ε, hε, hεγ⟩ := hγ.exists_assoc L₂.isInvertible L₃.isInvertible hα hδ
  refine isTensor_of_pairing hε (fun U V hV P s l => ?_) fun V s l => ?_
  · exact hγ.ext L₂.isInvertible L₃.isInvertible (V₀ := V)
      (E := fun W i => (L.connection.act (i.trans hV) P).comp (ε W (L₁.obj.res i s)))
      (E' := fun W i => ε W (L₁.obj.res i (L₁.connection.act hV P s)) +
        (ε W (L₁.obj.res i s)).comp (L₂₃.connection.act (i.trans hV) P))
      (fun {W W'} i j x => (L.connection.act_map (i.trans hV) j P _).trans
        (congrArg (L.connection.act _ P) ((hε.res j _ x).trans (by rw [res_res]))))
      (fun {W W'} i j x => by
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, res_add, hε.res, res_res]
        exact congrArg (_ + ε W' _ ·) (L₂₃.connection.act_map (i.trans hV) j P x))
      (fun W i t u => by
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, hεγ, hδd, hαd, hγd, map_add,
          AddMonoidHom.add_apply]
        rw [show L₁.obj.res i (L₁.connection.act hV P s) =
          L₁.connection.act (i.trans hV) P (L₁.obj.res i s) from L₁.connection.act_map hV i P s]
        abel) V le_rfl l |> fun e => by
        simpa only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, res_self] using e
  · exact hγ.ext L₂.isInvertible L₃.isInvertible (V₀ := V)
      (N := (Scheme.Modules.pushforward (zeroSection A T).left).obj
        (SheafOfModules.unit T.left.ringCatSheaf))
      (E := fun W i => (L.atZero W).comp (ε W (L₁.obj.res i s)))
      (E' := fun W i => (AddMonoidHom.mul (L₁.atZero W (L₁.obj.res i s))).comp (L₂₃.atZero W))
      (fun {W W'} i j x => (L.atZero_res j _).trans
        (congrArg (L.atZero W') ((hε.res j _ x).trans (by rw [res_res i j]))))
      (fun {W W'} i j x => by
        change T.left.presheaf.map (homOfLE ((zeroSection A T).left.preimage_mono j)).op
            (L₁.atZero W _ * L₂₃.atZero W x) = L₁.atZero W' _ * L₂₃.atZero W' _
        rw [map_mul, atZero_res _ j, atZero_res _ j, res_res])
      (fun W i t u => by
        change L.atZero W (ε W _ (γ W t u)) = L₁.atZero W _ * L₂₃.atZero W (γ W t u)
        rw [hεγ, hδ0, hα0, hγ0, _root_.mul_assoc]) V le_rfl l |> fun e => by
        change L.atZero V (ε V (L₁.obj.res le_rfl s) l) =
          L₁.atZero V (L₁.obj.res le_rfl s) * L₂₃.atZero V l at e
        rwa [res_self] at e

variable {M₁ M₂ M : ConnectionLineBundle A T'} {g : T' ⟶ T}

set_option maxHeartbeats 4000000 in
-- morphisms into a product are slow to unify
/-- Maps of families over one map of the bases carry tensor products to tensor products. -/
theorem IsTensor.nonempty_hom (h : IsTensor L₁ L₂ L) (h' : IsTensor M₁ M₂ M)
    (f₁ : Hom g L₁ M₁) (f₂ : Hom g L₂ M₂) : Nonempty (Hom g L M) := by
  obtain ⟨β, hβ, hd, h0⟩ := h.exists_pairing
  obtain ⟨β', hβ', hd', h0'⟩ := h'.exists_pairing
  let G := (A ◁ g).left
  let F : ∀ V : (A ⊗ T).left.Opens, Γ(L₁.obj, V) →+ Γ(L₂.obj, V) →+
      Γ((Scheme.Modules.pushforward G).obj M.obj, V) := fun V =>
    (AddMonoidHom.compHom' (pushApp G f₂.map V)).comp ((β' (G ⁻¹ᵁ V)).comp (pushApp G f₁.map V))
  obtain ⟨φ, hφ⟩ := hβ.exists_hom L₁.isInvertible L₂.isInvertible (F := F)
    (fun {W W'} i s t => by
      change M.obj.res (G.preimage_mono i) (β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W t)) =
        β' _ (pushApp G f₁.map W' _) (pushApp G f₂.map W' _)
      rw [hβ'.res, res_app_pushforward, res_app_pushforward])
    (fun W r s t => by
      change β' _ (pushApp G f₁.map W (r • s)) (pushApp G f₂.map W t) =
        G.app W r • β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W t)
      rw [app_smul_pushforward, hβ'.smul_left])
    fun W r s t => by
      change β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W (r • t)) =
        G.app W r • β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W t)
      rw [app_smul_pushforward, hβ'.smul_right]
  refine ⟨⟨φ, isIso_adjoint_of_isGenerator G φ L.isInvertible fun z => ?_,
    ⟨⟨_, whiskerLeft_snd A _⟩, fun U V hV P l => ?_⟩, fun V l => ?_⟩⟩
  · obtain ⟨W, -, e₁, e₂, hz, he₁, he₂⟩ := IsGeneratorPairing.exists_generators L₁.isInvertible
      L₂.isInvertible (W := ⊤) (x := G z) trivial
    refine ⟨W, β W e₁ e₂, hz, hβ.isGenerator he₁ he₂, ?_⟩
    rw [show pushApp G φ W (β W e₁ e₂) = β' _ (pushApp G f₁.map W e₁) (pushApp G f₂.map W e₂)
      from hφ W e₁ e₂]
    have := f₁.isIso_map
    have := f₂.isIso_map
    exact hβ'.isGenerator (isGenerator_app_of_adjoint_isIso G f₁.map L₁.isInvertible he₁)
      (isGenerator_app_of_adjoint_isIso G f₂.map L₂.isInvertible he₂)
  · have hb : ∀ {W : (A ⊗ T).left.Opens}, W ≤ (fst A T).left ⁻¹ᵁ U →
        G ⁻¹ᵁ W ≤ (fst A T').left ⁻¹ᵁ U := fun {W} i => by
      rw [← whiskerLeft_fst A g]
      exact G.preimage_mono i
    exact hβ.ext L₁.isInvertible L₂.isInvertible
      (E := fun W i => ((φ.app W).hom).comp (L.connection.act i P))
      (E' := fun W i => (M.connection.act (hb i) P).comp ((φ.app W).hom))
      (fun {W W'} i j x => (res_app_pushforward G φ j _).trans
        (congrArg (pushApp G φ W') (L.connection.act_map i j P x)))
      (fun {W W'} i j x => (M.connection.act_map (hb i) (G.preimage_mono j) P _).trans
        (congrArg (M.connection.act _ P) (res_app_pushforward G φ j x)))
      (fun W i s t => by
        change pushApp G φ W (L.connection.act i P (β W s t)) =
          M.connection.act (hb i) P (pushApp G φ W (β W s t))
        have e : ∀ s t, pushApp G φ W (β W s t) =
            β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W t) := hφ W
        rw [hd, map_add, e, e, e, hd']
        exact congrArg₂ (fun x y => β' _ x (pushApp G f₂.map W t) +
            β' _ (pushApp G f₁.map W s) y)
          (f₁.isHorizontal.2 U W i P s) (f₂.isHorizontal.2 U W i P t))
      V hV l
  · exact hβ.ext L₁.isInvertible L₂.isInvertible (V₀ := ⊤)
      (N := (Scheme.Modules.pushforward G).obj ((Scheme.Modules.pushforward
        (zeroSection A T').left).obj (SheafOfModules.unit T'.left.ringCatSheaf)))
      (E := fun W _ => (M.atZero (G ⁻¹ᵁ W)).comp (pushApp G φ W))
      (E' := fun W _ => (pullSection g (preimage_zeroSection g W)).toAddMonoidHom.comp
        (L.atZero W))
      (fun {W W'} _ j x => (M.atZero_res (G.preimage_mono j) _).trans
        (congrArg (M.atZero _) (res_app_pushforward G φ j x)))
      (fun {W W'} _ j x => by
        refine (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) _).trans
          (Eq.trans ?_ (congrArg (pullSection g (preimage_zeroSection g W'))
            (L.atZero_res j x)))
        exact (ConcreteCategory.congr_hom (Scheme.Hom.map_appLE _ _ _) _).symm)
      (fun W _ s t => by
        change M.atZero _ (pushApp G φ W (β W s t)) =
          pullSection g (preimage_zeroSection g W) (L.atZero W (β W s t))
        rw [show pushApp G φ W (β W s t) = β' _ (pushApp G f₁.map W s) (pushApp G f₂.map W t)
          from hφ W s t, h0', h0, map_mul]
        exact congrArg₂ (· * ·) (f₁.map_atZero W s) (f₂.map_atZero W t))
      V le_top l

set_option maxHeartbeats 800000 in
-- morphisms into a product are slow to unify
/-- A family maps to itself over the identity. -/
theorem nonempty_hom_self (L : ConnectionLineBundle A T) : Nonempty (Hom (𝟙 T) L L) := by
  let G := (A ◁ 𝟙 T).left
  have hG : ∀ V : (A ⊗ T).left.Opens, G ⁻¹ᵁ V ≤ V := fun V => by
    simp [G]
  let ψ : L.obj ⟶ (Scheme.Modules.pushforward G).obj L.obj :=
    ⟨{ app := fun V => ModuleCat.ofHom (X := L.obj.val.obj V)
        (Y := ((Scheme.Modules.pushforward G).obj L.obj).val.obj V)
        { toFun := fun s : Γ(L.obj, V.unop) => L.obj.res (hG V.unop) s
          map_add' := fun s s' => res_add (hG V.unop) s s'
          map_smul' := fun r s => (res_smul (hG V.unop) r s).trans
            (congrArg (fun x : Γ((A ⊗ T).left, G ⁻¹ᵁ V.unop) => x • L.obj.res (hG V.unop) s)
              (res_eq_app_of_eq_id (by simp [G]) (hG V.unop) r)) }
       naturality := fun {V V'} i =>
        ModuleCat.hom_ext <| LinearMap.ext fun (s : Γ(L.obj, V.unop)) =>
          ((res_res i.unop.le (hG V'.unop) s).trans
            (res_res (hG V.unop) (G.preimage_mono i.unop.le) s).symm) }⟩
  refine ⟨⟨ψ, isIso_adjoint_of_isGenerator G ψ L.isInvertible fun z => ?_,
    ⟨⟨_, whiskerLeft_snd A _⟩, fun U V hV P l => ?_⟩, fun V l => ?_⟩⟩
  · obtain ⟨W, hz, e, he⟩ := L.isInvertible.exists_isGenerator (G z)
    exact ⟨W, e, hz, he, he.res (hG W)⟩
  · exact L.connection.act_map hV (hG V) P l
  · refine (L.atZero_res (hG V) l).symm.trans ?_
    simp [pullSection, Scheme.Hom.appLE]
    rfl

/-- A tensor product is unique up to a map over the identity. -/
theorem IsTensor.nonempty_hom_id (h : IsTensor L₁ L₂ L) (h' : IsTensor L₁ L₂ L') :
    Nonempty (Hom (𝟙 T) L L') :=
  h.nonempty_hom h' (nonempty_hom_self L₁).some (nonempty_hom_self L₂).some

set_option maxHeartbeats 2000000 in
-- morphisms into a product are slow to unify
/-- Maps of families compose. -/
theorem nonempty_hom_comp {g' : T'' ⟶ T'} {N : ConnectionLineBundle A T''}
    (f : Hom g L M) (f' : Hom g' M N) : Nonempty (Hom (g' ≫ g) L N) := by
  let G := (A ◁ g).left
  let G' := (A ◁ g').left
  let H := (A ◁ (g' ≫ g)).left
  have hH : H = G' ≫ G := by simp [H, G, G']
  have hle : ∀ V : (A ⊗ T).left.Opens, H ⁻¹ᵁ V ≤ G' ⁻¹ᵁ G ⁻¹ᵁ V := fun V => by
    rw [hH]
    exact le_rfl
  let c : ∀ V : (A ⊗ T).left.Opens, Γ(L.obj, V) →+ Γ(N.obj, H ⁻¹ᵁ V) := fun V =>
    (AddMonoidHom.mk' (N.obj.res (hle V)) (res_add (hle V))).comp
      ((pushApp G' f'.map (G ⁻¹ᵁ V)).comp (pushApp G f.map V))
  let ψ : L.obj ⟶ (Scheme.Modules.pushforward H).obj N.obj :=
    ⟨{ app := fun V => ModuleCat.ofHom (X := L.obj.val.obj V)
        (Y := ((Scheme.Modules.pushforward H).obj N.obj).val.obj V)
        { toFun := fun s : Γ(L.obj, V.unop) => c V.unop s
          map_add' := map_add (c V.unop)
          map_smul' := fun r s => by
            change N.obj.res (hle V.unop)
                (pushApp G' f'.map _ (pushApp G f.map V.unop (r • s))) =
              H.app V.unop r • c V.unop s
            rw [app_smul_pushforward, app_smul_pushforward, res_smul]
            refine congrArg (· • c V.unop s) ?_
            exact res_app_app_of_eq_comp hH (hle V.unop) r }
       naturality := fun {V V'} i =>
        ModuleCat.hom_ext <| LinearMap.ext fun (s : Γ(L.obj, V.unop)) => by
          change N.obj.res (hle V'.unop) (pushApp G' f'.map _ (pushApp G f.map _ _)) =
            N.obj.res (H.preimage_mono i.unop.le) (N.obj.res (hle V.unop) _)
          refine (congrArg (fun x => N.obj.res (hle V'.unop) (pushApp G' f'.map _ x))
            (res_app_pushforward G f.map i.unop.le s).symm).trans ?_
          refine (congrArg (N.obj.res (hle V'.unop))
            (res_app_pushforward G' f'.map (G.preimage_mono i.unop.le) _).symm).trans ?_
          exact (res_res _ _ _).trans (res_res (hle V.unop) (H.preimage_mono i.unop.le) _).symm }⟩
  refine ⟨⟨ψ, isIso_adjoint_of_isGenerator H ψ L.isInvertible fun z => ?_,
    ⟨⟨_, whiskerLeft_snd A _⟩, fun U V hV P l => ?_⟩, fun V l => ?_⟩⟩
  · obtain ⟨W, hz, e, he⟩ := L.isInvertible.exists_isGenerator (H z)
    have := f.isIso_map
    have := f'.isIso_map
    exact ⟨W, e, hz, he, (isGenerator_app_of_adjoint_isIso G' f'.map M.isInvertible
      (isGenerator_app_of_adjoint_isIso G f.map L.isInvertible he)).res (hle W)⟩
  · refine (congrArg (fun x => N.obj.res (hle V) (pushApp G' f'.map _ x))
      (f.isHorizontal.2 U V hV P l)).trans ?_
    refine (congrArg (N.obj.res (hle V)) (f'.isHorizontal.2 U _ _ P _)).trans ?_
    exact N.connection.act_map _ (hle V) P _
  · change N.atZero _ (N.obj.res (hle V) (pushApp G' f'.map _ (pushApp G f.map V l))) = _
    refine ((N.atZero_res (hle V) _).symm.trans (congrArg _
      ((f'.map_atZero _ _).trans (congrArg _ (f.map_atZero V l))))).trans ?_
    exact res_appLE_appLE_of_eq_comp (show (g' ≫ g).left = g'.left ≫ g.left from rfl) _ _ _ _ _

end ClassicalLanglands.ConnectionLineBundle

end
