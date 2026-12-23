import Canon.ClassicalLanglands.LocalExtension
import Canon.ClassicalLanglands.TensorSheaf

/-!
# The pullback of a D-module tensored with a module with connection

For `p : Z ⟶ X`, a left `D_X`-module `M` and an `O_Z`-module `P` with a connection along `X`, the
sheaf `p^* M ⊗ P = p⁻¹M ⊗_{p⁻¹O_X} P` carries the connection `v (s ⊗ m) = v s ⊗ m + s ⊗ v m`,
which is natural in `M`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z S : Over (Spec (CommRingCat.of k))}

attribute [local instance] sectionsAlgebra

namespace RelativeBimodule

attribute [local instance] Classical.decEq

variable {X₀ Y₀ : TopCat.{u}} {f : X₀ ⟶ Y₀} {S₀ : (Opens X₀)ᵒᵖ ⥤ RingCat.{u}}
  {R₀ : (Opens Y₀)ᵒᵖ ⥤ RingCat.{u}} (T : RelativeBimodule f S₀ R₀) {M : PresheafOfModules.{u} R₀}
  {U : Opens X₀} {N : Type*} [AddCommGroup N]

/-- The additive map out of `T ⊗ M` given by a balanced compatible family of biadditive maps. -/
def additiveLift (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ N)
    (hR : ∀ V r t m, φ V (T.act V.2 (MulOpposite.op r) t) m = φ V t (r • m))
    (hV : ∀ (V V' : Nhds f U) (j : V'.1 ⟶ V.1) t m, φ V t m = φ V' t (M.map j.op m)) :
    T.TensorObj M U →+ N :=
  let G : T.TensorGen M U →+ N := DirectSum.toAddMonoid fun V =>
    TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]
  have hG : ∀ V t m, G (T.gen M V t m) = φ V t m := fun V t m => by
    change DirectSum.toAddMonoid (fun V => TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]) (DirectSum.of _ V _) = _
    rw [DirectSum.toAddMonoid_of]
    rfl
  QuotientAddGroup.lift (T.tensorRel M U).toAddSubgroup G fun x hx => by
    change G x = 0
    suffices ∀ s : S₀.obj (op U), G (s • x) = 0 by simpa using this 1
    have hgen : ∀ (s : S₀.obj (op U)) (V : Nhds f U) (t : T.carrier.obj (op U))
        (m : M.obj (op V.1)), s • T.gen M V t m = T.gen M V (s • t) m := by
      intro s V t m
      rw [gen, gen, ← map_smul, TensorProduct.smul_tmul']
    induction hx using Submodule.span_induction with
    | mem x hx =>
      intro s
      rcases hx with ⟨V, r, t, m, rfl⟩ | ⟨V, V', j, t, m, rfl⟩
      · rw [smul_sub, hgen, hgen, map_sub, hG, hG, ← map_smul, hR, sub_self]
      · rw [smul_sub, map_sub, sub_eq_zero]
        exact (congrArg G (hgen s V t m)).trans ((hG _ _ _).trans ((hV V V' j _ m).trans
          ((hG _ _ _).symm.trans (congrArg G (hgen s V' t _).symm))))
    | zero => intro s; rw [smul_zero, map_zero]
    | add x y _ _ hx hy => intro s; rw [smul_add, map_add, hx, hy, add_zero]
    | smul a x _ hx => intro s; rw [smul_smul]; exact hx (s * a)

lemma additiveLift_tmul (φ : ∀ V : Nhds f U, T.carrier.obj (op U) →+ M.obj (op V.1) →+ N)
    (hR hV) (V : Nhds f U) (t : T.carrier.obj (op U)) (m : M.obj (op V.1)) :
    T.additiveLift φ hR hV (T.tmul V t m) = φ V t m := by
  change DirectSum.toAddMonoid (fun V => TensorProduct.liftAddHom (φ V) fun z t m => by
      rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply]) (DirectSum.of _ V _) = _
  rw [DirectSum.toAddMonoid_of]
  rfl

end RelativeBimodule

namespace ConnectionAlong

variable {p : Z ⟶ X} {q : Z ⟶ S} {P : Z.left.Modules} (C : ConnectionAlong p q P)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The presheaf `p⁻¹M ⊗ P`, before sheafification. -/
abbrev preTensor : PresheafOfModules.{u} Z.left.ringCatSheaf.obj :=
  (moduleBimodule p P).tensorObj ((forgetAction X).obj M).val

/-- The class of `t ⊗ m` in the presheaf `p⁻¹M ⊗ P`. -/
def pair {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V))
    (m : DSections M U) : (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V :=
  (moduleBimodule p P).tmul ⟨U, h⟩ t m

section Presheaf

variable {M} {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)

lemma pair_add (t : Γ(P, V)) (m n : DSections M U) :
    pair M h t (m + n) = pair M h t m + pair M h t n :=
  (moduleBimodule p P).tmul_add (M := underlyingModule M) ⟨U, h⟩ t m n

lemma add_pair (t t' : Γ(P, V)) (m : DSections M U) :
    pair M h (t + t') m = pair M h t m + pair M h t' m :=
  (moduleBimodule p P).add_tmul (M := underlyingModule M) ⟨U, h⟩ t t' m

lemma pullSection_pair (a : Γ(X.left, U)) (t : Γ(P, V)) (m : DSections M U) :
    pair M h (pullSection p h a • t) m = pair M h t (functionSMul M a m) :=
  (moduleBimodule p P).act_tmul (M := underlyingModule M) ⟨U, h⟩ a t m

lemma pair_restrict {U' : X.left.Opens} (hU : U' ≤ U) (h' : V ≤ p.left ⁻¹ᵁ U') (t : Γ(P, V))
    (m : DSections M U) : pair M h' t (restrictDSection M hU m) = pair M h t m :=
  (moduleBimodule p P).tmul_map (M := underlyingModule M) ⟨U, h⟩ (V' := ⟨U', h'⟩) (homOfLE hU) t m

lemma restrictDSection_vectorFieldSMul {U' : X.left.Opens} (hU : U' ≤ U) (v : vectorFields X U)
    (m : DSections M U) :
    restrictDSection M hU (vectorFieldSMul M v m) =
      vectorFieldSMul M (restrictVectorField hU v) (restrictDSection M hU m) :=
  PresheafOfModules.map_smul M.val (homOfLE hU).op v.1 m

lemma restrictDSection_functionSMul {U' : X.left.Opens} (hU : U' ≤ U) (a : Γ(X.left, U))
    (m : DSections M U) :
    restrictDSection M hU (functionSMul M a m) =
      functionSMul M (restrictSections X hU a) (restrictDSection M hU m) :=
  (PresheafOfModules.map_smul M.val (homOfLE hU).op (mulOn X U a) m).trans
    (congrArg (fun D : differentialOperatorsOn X U' => operatorSMul M D (restrictDSection M hU m))
      (ConcreteCategory.congr_hom
        ((structureToDifferentialOperatorSheaf X).hom.naturality (homOfLE hU).op) a).symm)

lemma vectorFieldSMul_lie (v w : vectorFields X U) (m : DSections M U) :
    vectorFieldSMul M ⁅v, w⁆ m =
      vectorFieldSMul M v (vectorFieldSMul M w m) - vectorFieldSMul M w (vectorFieldSMul M v m) :=
  (sub_smul (R := (differentialOperatorSheaf X).obj.obj (op U)) (M := M.val.obj (op U))
    (v.1 * w.1) (w.1 * v.1) m).trans
    (congrArg₂ (· - ·) (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) v.1 w.1 m)
      (mul_smul (α := (differentialOperatorSheaf X).obj.obj (op U)) w.1 v.1 m))

/-- `v t ⊗ m + t ⊗ v m`. -/
def derive (v : vectorFields X U) (t : Γ(P, V)) (m : DSections M U) :
    (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V :=
  pair M h (C.act h v t) m + pair M h t (vectorFieldSMul M v m)

lemma derive_restrict {U' : X.left.Opens} (hU : U' ≤ U) (h' : V ≤ p.left ⁻¹ᵁ U')
    (v : vectorFields X U) (t : Γ(P, V)) (m : DSections M U) :
    C.derive h' (restrictVectorField hU v) t (restrictDSection M hU m) = C.derive h v t m :=
  congrArg₂ (· + ·)
    ((congrArg (fun w => pair M h' w (restrictDSection M hU m)) (C.act_restrict hU h' v t)).trans
      (pair_restrict h hU h' (C.act h v t) m))
    ((congrArg (pair M h' t) (restrictDSection_vectorFieldSMul hU v m).symm).trans
      (pair_restrict h hU h' t (vectorFieldSMul M v m)))

lemma derive_pullSection (v : vectorFields X U) (a : Γ(X.left, U)) (t : Γ(P, V))
    (m : DSections M U) :
    C.derive h v (pullSection p h a • t) m = C.derive h v t (functionSMul M a m) :=
  have h₁ : pair M h (C.act h v (pullSection p h a • t)) m =
      pair M h t (functionSMul M (vectorFieldApply v a) m) +
        pair M h (C.act h v t) (functionSMul M a m) :=
    (congrArg (fun w => pair M h w m) (C.act_leibniz h a v t)).trans
      ((add_pair h _ _ m).trans
        (congrArg₂ (· + ·) (pullSection_pair h (vectorFieldApply v a) t m)
          (pullSection_pair h a (C.act h v t) m)))
  have h₂ : pair M h (pullSection p h a • t) (vectorFieldSMul M v m) =
      pair M h t (functionSMul M a (vectorFieldSMul M v m)) :=
    pullSection_pair h a t (vectorFieldSMul M v m)
  have h₃ : pair M h t (vectorFieldSMul M v (functionSMul M a m)) =
      pair M h t (functionSMul M (vectorFieldApply v a) m) +
        pair M h t (functionSMul M a (vectorFieldSMul M v m)) :=
    (congrArg (pair M h t) (vectorFieldSMul_functionSMul M v a m)).trans (pair_add h t _ _)
  (congrArg₂ (· + ·) h₁ h₂).trans (((add_assoc _ _ _).trans (add_left_comm _ _ _)).trans
    (congrArg (pair M h (C.act h v t) (functionSMul M a m) + ·) h₃.symm))

lemma restrict_derive {V' : Z.left.Opens} (i : V' ≤ V) (v : vectorFields X U) (t : Γ(P, V))
    (m : DSections M U) :
    (moduleBimodule p P).restrict (homOfLE i) (C.derive h v t m) =
      C.derive (i.trans h) v (restrictModuleSection P i t) m :=
  (map_add ((moduleBimodule p P).restrict (M := underlyingModule M) (homOfLE i)) _ _).trans
    (congrArg₂ (· + ·)
      (((moduleBimodule p P).restrict_tmul (M := underlyingModule M) (homOfLE i) ⟨U, h⟩
          (C.act h v t) m).trans
        (congrArg (fun w => pair M (i.trans h) w m) (C.act_map h i v t)))
      ((moduleBimodule p P).restrict_tmul (M := underlyingModule M) (homOfLE i) ⟨U, h⟩ t
        (vectorFieldSMul M v m)))

lemma derive_add (v : vectorFields X U) (t : Γ(P, V)) (m n : DSections M U) :
    C.derive h v t (m + n) = C.derive h v t m + C.derive h v t n :=
  (congrArg₂ (· + ·) (pair_add h (C.act h v t) m n)
    ((congrArg (pair M h t) (smul_add (M := (differentialOperatorSheaf X).obj.obj (op U))
      (A := M.val.obj (op U)) v.1 m n)).trans (pair_add h t _ _))).trans
      (add_add_add_comm _ _ _ _)

lemma add_derive (v : vectorFields X U) (t t' : Γ(P, V)) (m : DSections M U) :
    C.derive h v (t + t') m = C.derive h v t m + C.derive h v t' m :=
  (congrArg₂ (· + ·) ((congrArg (fun w => pair M h w m) (map_add (C.act h v) t t')).trans
    (add_pair h _ _ m)) (add_pair h t t' _)).trans (add_add_add_comm _ _ _ _)

private lemma sub_add_sub_eq_cross {G : Type*} [AddCommGroup G] (a b c d x y : G) :
    a - b + (c - d) = (a + x) + (y + c) - ((b + y) + (x + d)) := by abel

end Presheaf

variable {U₀ : X.left.Opens} (v : vectorFields X U₀)

lemma inf_le_preimage {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (U : RelativeBimodule.Nhds p.left.base V) : V ≤ p.left ⁻¹ᵁ (U.1 ⊓ U₀) :=
  fun _ hy => ⟨U.2 hy, hV hy⟩

/-- The vector field acting on the pairs with second entry on a given open. -/
def deriveHom {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (U : RelativeBimodule.Nhds p.left.base V) :
    Γ(P, V) →+ DSections M U.1 →+
      (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V :=
  AddMonoidHom.mk' (fun t => AddMonoidHom.mk'
      (fun m => C.derive (inf_le_preimage hV U) (restrictVectorField inf_le_right v) t
        (restrictDSection M inf_le_left m))
      fun m n => (congrArg (C.derive _ _ t) (map_add _ m n)).trans (C.derive_add _ _ t _ _))
    fun t t' => AddMonoidHom.ext fun m => C.add_derive _ _ t t' _

lemma deriveHom_pullSection {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (U : RelativeBimodule.Nhds p.left.base V) (a : Γ(X.left, U.1)) (t : Γ(P, V))
    (m : DSections M U.1) :
    C.deriveHom M v hV U (pullSection p U.2 a • t) m =
      C.deriveHom M v hV U t (functionSMul M a m) :=
  have e : pullSection p (inf_le_preimage hV U) (restrictSections X inf_le_left a) =
      pullSection p U.2 a :=
    ConcreteCategory.congr_hom (Scheme.Hom.map_appLE p.left _ (homOfLE inf_le_left).op) a
  (congrArg (fun w : Γ(Z.left, V) => C.derive (inf_le_preimage hV U)
      (restrictVectorField inf_le_right v) (w • t) (restrictDSection M inf_le_left m)) e.symm).trans
    ((C.derive_pullSection (inf_le_preimage hV U) (restrictVectorField inf_le_right v)
      (restrictSections X inf_le_left a) t (restrictDSection M inf_le_left m)).trans
      (congrArg (C.derive (inf_le_preimage hV U) (restrictVectorField inf_le_right v) t)
        (restrictDSection_functionSMul (inf_le_left : U.1 ⊓ U₀ ≤ U.1) a m).symm))

lemma deriveHom_restrict {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (U U' : RelativeBimodule.Nhds p.left.base V) (j : U'.1 ≤ U.1) (t : Γ(P, V))
    (m : DSections M U.1) :
    C.deriveHom M v hV U t m = C.deriveHom M v hV U' t (restrictDSection M j m) :=
  (C.derive_restrict (inf_le_preimage hV U) (inf_le_inf_right U₀ j) (inf_le_preimage hV U')
      (restrictVectorField inf_le_right v) t (restrictDSection M inf_le_left m)).symm.trans
    (congrArg (C.derive (inf_le_preimage hV U') (restrictVectorField inf_le_right v) t)
      ((resAb_resAb M.val.presheaf (inf_le_left : U.1 ⊓ U₀ ≤ U.1) (inf_le_inf_right U₀ j) m).trans
        (resAb_resAb M.val.presheaf j (inf_le_left : U'.1 ⊓ U₀ ≤ U'.1) m).symm))

/-- The action of a vector field `v` on an open `U₀` of `X` on the presheaf tensor product
`p⁻¹M ⊗ P` over an open above `U₀`: `t ⊗ m ↦ v t ⊗ m + t ⊗ v m`, the section `m` being restricted
to `U₀` first.

See more: standard textbooks -/
def preAct {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀) :
    (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V →+
      (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V :=
  (moduleBimodule p P).additiveLift (fun U => C.deriveHom M v hV U)
    (fun U a t m => C.deriveHom_pullSection M v hV U a t m)
    fun U U' j t m => C.deriveHom_restrict M v hV U U' j.le t m

lemma preAct_pair {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀) {U : X.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (hU : U ≤ U₀) (t : Γ(P, V)) (m : DSections M U) :
    C.preAct M v hV (pair M h t m) = C.derive h (restrictVectorField hU v) t m :=
  ((moduleBimodule p P).additiveLift_tmul (M := underlyingModule M) (fun U => C.deriveHom M v hV U)
      _ _ ⟨U, h⟩ t m).trans
    (C.derive_restrict h (inf_le_left : U ⊓ U₀ ≤ U) (inf_le_preimage hV ⟨U, h⟩)
      (restrictVectorField hU v) t m)

lemma exists_pair_le {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    {N : Type*} [AddCommGroup N]
    {φ ψ : (moduleBimodule p P).TensorObj ((forgetAction X).obj M).val V →+ N}
    (h : ∀ (U : X.left.Opens) (_ : U ≤ U₀) (hU : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V))
      (m : DSections M U), φ (pair M hU t m) = ψ (pair M hU t m)) : φ = ψ :=
  (moduleBimodule p P).tensor_ext fun U t m =>
    (congrArg φ (pair_restrict U.2 (inf_le_left : U.1 ⊓ U₀ ≤ U.1) (inf_le_preimage hV U)
        t m).symm).trans
      ((h _ inf_le_right _ t _).trans (congrArg ψ (pair_restrict U.2
        (inf_le_left : U.1 ⊓ U₀ ≤ U.1) (inf_le_preimage hV U) t m)))

/-- The action on the presheaf `p⁻¹M ⊗ P` as natural endomorphisms. -/
def preActLocalEnd : LocalEnd ((preTensor (P := P) (p := p) M).presheaf) (p.left ⁻¹ᵁ U₀) :=
  LocalEnd.ofFamily (fun hV => C.preAct M v hV) fun {V W} hV i => DFunLike.congr_fun (exists_pair_le M hV
    (φ := AddMonoidHom.comp ((moduleBimodule p P).restrict (homOfLE i)).toAddMonoidHom
      (C.preAct M v hV))
    (ψ := AddMonoidHom.comp (C.preAct M v (i.trans hV))
      ((moduleBimodule p P).restrict (homOfLE i)).toAddMonoidHom)
    fun U hU₀ hU t m =>
      (congrArg ((moduleBimodule p P).restrict (homOfLE i)) (C.preAct_pair M v hV hU hU₀ t m)).trans
        ((C.restrict_derive hU i _ t m).trans
          (((congrArg (C.preAct M v (i.trans hV))
            ((moduleBimodule p P).restrict_tmul (M := underlyingModule M) (homOfLE i) ⟨U, hU⟩ t m)).trans
              (C.preAct_pair M v (i.trans hV) (i.trans hU) hU₀ _ m)).symm)))

/-- The abelian sheaf underlying `p^* M ⊗ P`. -/
abbrev tensorAb (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    TopCat.Sheaf AddCommGrpCat.{u} Z.left.toTopCat :=
  (SheafOfModules.toSheaf _).obj (tensorSheaf p P M)

/-- The map from the presheaf tensor product to its sheafification. -/
abbrev toTensorSheaf (p : Z ⟶ X) (P : Z.left.Modules)
    (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    (preTensor (p := p) (P := P) M).presheaf ⟶ (tensorAb p P M).obj :=
  CategoryTheory.toSheafify (Opens.grothendieckTopology Z.left) (preTensor (p := p) (P := P) M).presheaf

instance : Presheaf.IsLocallyInjective (Opens.grothendieckTopology Z.left)
    (toTensorSheaf p P M) :=
  (inferInstance : Presheaf.IsLocallyInjective _
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Z.left)
      (preTensor (p := p) (P := P) M).presheaf))

instance : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Z.left)
    (toTensorSheaf p P M) :=
  inferInstanceAs (Presheaf.IsLocallySurjective _
    (CategoryTheory.toSheafify (Opens.grothendieckTopology Z.left)
      (preTensor (p := p) (P := P) M).presheaf))

variable {M}

/-- The section `t ⊗ m` of `p^* M ⊗ P`. -/
def tensorSection {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V))
    (m : DSections M U) : Γ(tensorSheaf p P M, V) :=
  (toTensorSheaf p P M).app (op V) (pair M h t m)

lemma smul_tensorSection {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (a : Γ(Z.left, V)) (t : Γ(P, V)) (m : DSections M U) :
    a • tensorSection h t m = tensorSection h (a • t) m :=
  ((PresheafOfModules.toSheafify (𝟙 Z.left.ringCatSheaf.obj) (toTensorSheaf p P M)).app
      (op V)).hom.map_smul a (pair M h t m) |>.symm.trans
    (congrArg ((toTensorSheaf p P M).app (op V))
      ((moduleBimodule p P).smul_tmul (M := underlyingModule M) (V := ⟨U, h⟩) a t m))

lemma restrict_tensorSection {V V' : Z.left.Opens} (i : V' ≤ V) {U : X.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V)) (m : DSections M U) :
    restrictModuleSection (tensorSheaf p P M) i (tensorSection h t m) =
      tensorSection (i.trans h) (restrictModuleSection P i t) m :=
  (app_resAb (toTensorSheaf p P M) i (pair M h t m)).symm.trans
    (congrArg ((toTensorSheaf p P M).app (op V'))
      ((moduleBimodule p P).restrict_tmul (M := underlyingModule M) (homOfLE i) ⟨U, h⟩ t m))

lemma tensorSection_restrict {V : Z.left.Opens} {U U' : X.left.Opens} (hU : U' ≤ U)
    (h' : V ≤ p.left ⁻¹ᵁ U') (t : Γ(P, V)) (m : DSections M U) :
    tensorSection h' t (restrictDSection M hU m) =
      tensorSection (h'.trans fun _ hz => hU hz) t m :=
  congrArg ((toTensorSheaf p P M).app (op V)) (pair_restrict _ hU h' t m)

lemma tensorSection_add {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (t : Γ(P, V)) (m n : DSections M U) :
    tensorSection h t (m + n) = tensorSection h t m + tensorSection h t n :=
  (congrArg ((toTensorSheaf p P M).app (op V)) (pair_add h t m n)).trans
    (map_add ((toTensorSheaf p P M).app (op V)).hom _ _)

lemma add_tensorSection {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (t t' : Γ(P, V)) (m : DSections M U) :
    tensorSection h (t + t') m = tensorSection h t m + tensorSection h t' m :=
  (congrArg ((toTensorSheaf p P M).app (op V)) (add_pair h t t' m)).trans
    (map_add ((toTensorSheaf p P M).app (op V)).hom _ _)

lemma pullSection_tensorSection {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U)
    (a : Γ(X.left, U)) (t : Γ(P, V)) (m : DSections M U) :
    tensorSection h (pullSection p h a • t) m = tensorSection h t (functionSMul M a m) :=
  congrArg ((toTensorSheaf p P M).app (op V)) (pullSection_pair h a t m)

/-- Two natural families of additive maps out of `p^* M ⊗ P` agree if they agree on the sections
`t ⊗ m` with `m` defined inside a given open. -/
lemma tensorSheaf_hom_ext {G : TopCat.Sheaf AddCommGrpCat.{u} Z.left.toTopCat} {U₀ : X.left.Opens}
    {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    {a b : ∀ W : Z.left.Opens, W ≤ V → (Γ(tensorSheaf p P M, W) →+ G.obj.obj (op W))}
    (ha : ∀ (W W' : Z.left.Opens) (hW : W ≤ V) (i : W' ≤ W) (s : Γ(tensorSheaf p P M, W)),
      resAb G.obj i (a W hW s) =
        a W' (i.trans hW) (restrictModuleSection (tensorSheaf p P M) i s))
    (hb : ∀ (W W' : Z.left.Opens) (hW : W ≤ V) (i : W' ≤ W) (s : Γ(tensorSheaf p P M, W)),
      resAb G.obj i (b W hW s) =
        b W' (i.trans hW) (restrictModuleSection (tensorSheaf p P M) i s))
    (h : ∀ (W : Z.left.Opens) (hW : W ≤ V) (U : X.left.Opens) (_ : U ≤ U₀)
      (hU : W ≤ p.left ⁻¹ᵁ U) (t : Γ(P, W)) (m : DSections M U),
      a W hW (tensorSection hU t m) = b W hW (tensorSection hU t m))
    {W : Z.left.Opens} (hW : W ≤ V) (s : Γ(tensorSheaf p P M, W)) : a W hW s = b W hW s :=
  eq_of_eq_on_image (toTensorSheaf p P M) (G := G) (a := fun W hW => a W hW)
    (b := fun W hW => b W hW) ha hb
    (fun W hW x => DFunLike.congr_fun (exists_pair_le M (hW.trans hV)
      (φ := (a W hW).comp ((toTensorSheaf p P M).app (op W)).hom)
      (ψ := (b W hW).comp ((toTensorSheaf p P M).app (op W)).hom)
      fun U hU₀ hU t m => h W hW U hU₀ hU t m) x) hW s

variable (M)

/-- The covariant derivative on `p^* M ⊗ P` along a vector field `v` on an open of `X`: the map
extended from `t ⊗ m ↦ v t ⊗ m + t ⊗ v m`.

See more: standard textbooks -/
def tensorAct {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀) :
    Γ(tensorSheaf p P M, V) →+ Γ(tensorSheaf p P M, V) :=
  (C.preActLocalEnd M v).extend (toTensorSheaf p P M) hV

lemma restrict_tensorAct {V V' : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀) (i : V' ≤ V)
    (s : Γ(tensorSheaf p P M, V)) :
    restrictModuleSection (tensorSheaf p P M) i (C.tensorAct M v hV s) =
      C.tensorAct M v (i.trans hV) (restrictModuleSection (tensorSheaf p P M) i s) :=
  @LocalEnd.extend_res _ _ (tensorAb p P M) (toTensorSheaf p P M) (_) (_) _ (C.preActLocalEnd M v) _ _ hV i s

lemma tensorAct_tensorSection {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀) {U : X.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (hU : U ≤ U₀) (t : Γ(P, V)) (m : DSections M U) :
    C.tensorAct M v hV (tensorSection h t m) =
      tensorSection h (C.act h (restrictVectorField hU v) t) m +
        tensorSection h t (vectorFieldSMul M (restrictVectorField hU v) m) := by
  have e : C.tensorAct M v hV (tensorSection h t m) =
      (toTensorSheaf p P M).app (op V) (C.preAct M v hV (pair M h t m)) :=
    LocalEnd.extend_app (C.preActLocalEnd M v) hV (pair M h t m)
  exact e.trans ((congrArg ((toTensorSheaf p P M).app (op V)) (C.preAct_pair M v hV h hU t m)).trans
    (map_add ((toTensorSheaf p P M).app (op V)).hom _ _))

lemma tensorAct_add (v w : vectorFields X U₀) {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M (v + w) hV s = C.tensorAct M v hV s + C.tensorAct M w hV s :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => C.tensorAct M (v + w) (hW.trans hV))
    (b := fun _ hW => C.tensorAct M v (hW.trans hV) + C.tensorAct M w (hW.trans hV))
    (fun W W' hW i s => C.restrict_tensorAct M (v + w) (hW.trans hV) i s)
    (fun W W' hW i s => (map_add (restrictModuleSection _ i) _ _).trans
      (congrArg₂ (· + ·) (C.restrict_tensorAct M v _ i s) (C.restrict_tensorAct M w _ i s)))
    (fun W hW U hU₀ hU t m =>
      have e : restrictVectorField hU₀ (v + w) =
          restrictVectorField hU₀ v + restrictVectorField hU₀ w :=
        Subtype.ext (map_add (restrictOperators X hU₀) v.1 w.1)
      have e₁ : tensorSection hU (C.act hU (restrictVectorField hU₀ (v + w)) t) m =
          tensorSection hU (C.act hU (restrictVectorField hU₀ v) t) m +
            tensorSection hU (C.act hU (restrictVectorField hU₀ w) t) m :=
        (congrArg (fun z => tensorSection hU z m) ((congrArg (C.act hU · t) e).trans
          (DFunLike.congr_fun (map_add (C.act hU) _ _) t))).trans (add_tensorSection hU _ _ m)
      have e₂ : tensorSection hU t (vectorFieldSMul M (restrictVectorField hU₀ (v + w)) m) =
          tensorSection hU t (vectorFieldSMul M (restrictVectorField hU₀ v) m) +
            tensorSection hU t (vectorFieldSMul M (restrictVectorField hU₀ w) m) :=
        (congrArg (tensorSection hU t) ((congrArg (vectorFieldSMul M · m) e).trans
          (add_smul (R := (differentialOperatorSheaf X).obj.obj (op U))
            (M := M.val.obj (op U)) _ _ m))).trans (tensorSection_add hU t _ _)
      ((C.tensorAct_tensorSection M (v + w) _ hU hU₀ t m).trans
        ((congrArg₂ (· + ·) e₁ e₂).trans (add_add_add_comm _ _ _ _))).trans
        (congrArg₂ (· + ·) (C.tensorAct_tensorSection M v _ hU hU₀ t m)
          (C.tensorAct_tensorSection M w _ hU hU₀ t m)).symm)
    le_rfl s

lemma restrict_pullSection_smul {N : Z.left.Modules} {V V' : Z.left.Opens} {U : X.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U) (i : V' ≤ V) (a : Γ(X.left, U)) (s : Γ(N, V)) :
    restrictModuleSection N i (pullSection p h a • s) =
      pullSection p (i.trans h) a • restrictModuleSection N i s :=
  (Scheme.Modules.map_smul N (homOfLE i) (pullSection p h a) s).trans
    (congrArg (fun r : Γ(Z.left, V') => r • restrictModuleSection N i s)
      (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map p.left h (homOfLE i).op) a))

lemma pullSection_restrict {V : Z.left.Opens} {U U' : X.left.Opens} (hU : U' ≤ U)
    (h' : V ≤ p.left ⁻¹ᵁ U') (a : Γ(X.left, U)) :
    pullSection p h' (restrictSections X hU a) = pullSection p (h'.trans fun _ hz => hU hz) a :=
  ConcreteCategory.congr_hom (Scheme.Hom.map_appLE p.left h' (homOfLE hU).op) a

/-- Multiplication by a function, as an additive map. -/
abbrev smulHom (N : Z.left.Modules) {V : Z.left.Opens} (r : Γ(Z.left, V)) : Γ(N, V) →+ Γ(N, V) :=
  DistribSMul.toAddMonoidHom Γ(N, V) r

lemma tensorAct_restrict {U₁ : X.left.Opens} (hU₁ : U₁ ≤ U₀) {V : Z.left.Opens}
    (hV : V ≤ p.left ⁻¹ᵁ U₁) (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M (restrictVectorField hU₁ v) hV s =
      C.tensorAct M v (hV.trans fun _ hz => hU₁ hz) s :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => C.tensorAct M (restrictVectorField hU₁ v) (hW.trans hV))
    (b := fun _ hW => C.tensorAct M v ((hW.trans hV).trans fun _ hz => hU₁ hz))
    (fun _ _ hW i s => C.restrict_tensorAct M _ (hW.trans hV) i s)
    (fun _ _ _ i s => C.restrict_tensorAct M v _ i s)
    (fun _ _ _ hU₁' hU t m =>
      (C.tensorAct_tensorSection M _ _ hU hU₁' t m).trans
        (C.tensorAct_tensorSection M v _ hU (hU₁'.trans hU₁) t m).symm)
    le_rfl s

lemma restrictVectorField_smul {U U' : X.left.Opens} (h : U' ≤ U) (a : Γ(X.left, U))
    (w : vectorFields X U) :
    restrictVectorField h (a • w) = restrictSections X h a • restrictVectorField h w :=
  Subtype.ext (Subtype.ext (funext fun W => LinearMap.ext fun s =>
    congrArg (· * w.1.1 ⟨W.1, W.2.trans h⟩ s) (restrictSections_restrictSections X h W.2 a).symm))

lemma tensorAct_smul (a : Γ(X.left, U₀)) {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M (a • v) hV s = pullSection p hV a • C.tensorAct M v hV s :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => C.tensorAct M (a • v) (hW.trans hV))
    (b := fun _ hW => (smulHom (tensorSheaf p P M) (pullSection p (hW.trans hV) a)).comp
      (C.tensorAct M v (hW.trans hV)))
    (fun _ _ hW i s => C.restrict_tensorAct M (a • v) (hW.trans hV) i s)
    (fun _ _ hW i s => (restrict_pullSection_smul (hW.trans hV) i a _).trans
      (congrArg (_ • ·) (C.restrict_tensorAct M v (hW.trans hV) i s)))
    (fun W hW U hU₀ hU t m =>
      have e : pullSection p hU (restrictSections X hU₀ a) = pullSection p (hW.trans hV) a :=
        pullSection_restrict hU₀ hU a
      have ev := restrictVectorField_smul hU₀ a v
      have e₁ : tensorSection hU (C.act hU (restrictVectorField hU₀ (a • v)) t) m =
          pullSection p (hW.trans hV) a •
            tensorSection hU (C.act hU (restrictVectorField hU₀ v) t) m :=
        (congrArg (fun z => tensorSection hU z m) ((congrArg (C.act hU · t) ev).trans
          ((C.act_smul hU _ _ t).trans
            (congrArg (fun r : Γ(Z.left, W) => r • C.act hU _ t) e)))).trans
          (smul_tensorSection hU _ _ m).symm
      have e₂ : tensorSection hU t (vectorFieldSMul M (restrictVectorField hU₀ (a • v)) m) =
          pullSection p (hW.trans hV) a •
            tensorSection hU t (vectorFieldSMul M (restrictVectorField hU₀ v) m) :=
        ((congrArg (tensorSection hU t) ((congrArg (vectorFieldSMul M · m) ev).trans
          (vectorFieldSMul_smul M _ _ m))).trans (pullSection_tensorSection hU _ t _).symm).trans
          ((congrArg (fun r : Γ(Z.left, W) => tensorSection hU (r • t) _) e).trans
            (smul_tensorSection hU _ t _).symm)
      ((C.tensorAct_tensorSection M (a • v) _ hU hU₀ t m).trans
        ((congrArg₂ (· + ·) e₁ e₂).trans (smul_add _ _ _).symm)).trans
          (congrArg (_ • ·) (C.tensorAct_tensorSection M v _ hU hU₀ t m).symm))
    le_rfl s

lemma tensorAct_leibniz (a : Γ(X.left, U₀)) {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M v hV (pullSection p hV a • s) =
      pullSection p hV (vectorFieldApply v a) • s + pullSection p hV a • C.tensorAct M v hV s :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => (C.tensorAct M v (hW.trans hV)).comp
      (smulHom (tensorSheaf p P M) (pullSection p (hW.trans hV) a)))
    (b := fun _ hW => smulHom (tensorSheaf p P M) (pullSection p (hW.trans hV) (vectorFieldApply v a))
      + (smulHom (tensorSheaf p P M) (pullSection p (hW.trans hV) a)).comp
        (C.tensorAct M v (hW.trans hV)))
    (fun _ _ hW i s => (C.restrict_tensorAct M v (hW.trans hV) i _).trans
      (congrArg (C.tensorAct M v (i.trans (hW.trans hV)))
        (restrict_pullSection_smul (hW.trans hV) i a s)))
    (fun _ _ hW i s => (map_add (restrictModuleSection (tensorSheaf p P M) i) _ _).trans
      (congrArg₂ (· + ·) (restrict_pullSection_smul (hW.trans hV) i _ s)
        ((restrict_pullSection_smul (hW.trans hV) i a _).trans
          (congrArg (_ • ·) (C.restrict_tensorAct M v (hW.trans hV) i s)))))
    (fun W hW U hU₀ hU t m =>
      have e : pullSection p hU (restrictSections X hU₀ a) = pullSection p (hW.trans hV) a :=
        pullSection_restrict hU₀ hU a
      have e' : pullSection p hU (vectorFieldApply (restrictVectorField hU₀ v)
          (restrictSections X hU₀ a)) = pullSection p (hW.trans hV) (vectorFieldApply v a) :=
        (congrArg (pullSection p hU) (restrictSections_vectorFieldApply hU₀ v a).symm).trans
          (pullSection_restrict hU₀ hU _)
      have et : C.act hU (restrictVectorField hU₀ v) (pullSection p (hW.trans hV) a • t) =
          pullSection p (hW.trans hV) (vectorFieldApply v a) • t +
            pullSection p (hW.trans hV) a • C.act hU (restrictVectorField hU₀ v) t :=
        (congrArg (fun r : Γ(Z.left, W) => C.act hU (restrictVectorField hU₀ v) (r • t)) e.symm).trans
          ((C.act_leibniz hU _ _ t).trans
            (congrArg₂ (fun r r' : Γ(Z.left, W) => r • t + r' • C.act hU _ t) e' e))
      ((congrArg (C.tensorAct M v (hW.trans hV)) (smul_tensorSection hU _ t m)).trans
        ((C.tensorAct_tensorSection M v _ hU hU₀ _ m).trans
          ((congrArg₂ (· + ·)
            ((congrArg (fun z => tensorSection hU z m) et).trans
              ((add_tensorSection hU _ _ m).trans (congrArg₂ (· + ·)
                (smul_tensorSection hU _ t m).symm (smul_tensorSection hU _ _ m).symm)))
            (smul_tensorSection hU _ t _).symm).trans
            ((add_assoc _ _ _).trans (congrArg (_ + ·) (smul_add _ _ _).symm))))).trans
        (congrArg (_ + ·) (congrArg (_ • ·) (C.tensorAct_tensorSection M v _ hU hU₀ t m).symm)))
    le_rfl s

lemma tensorAct_const {W₀ : S.left.Opens} {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (hq : V ≤ q.left ⁻¹ᵁ W₀) (r : Γ(S.left, W₀)) (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M v hV (pullSection q hq r • s) = pullSection q hq r • C.tensorAct M v hV s :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => (C.tensorAct M v (hW.trans hV)).comp
      (smulHom (tensorSheaf p P M) (pullSection q (hW.trans hq) r)))
    (b := fun _ hW => (smulHom (tensorSheaf p P M) (pullSection q (hW.trans hq) r)).comp
      (C.tensorAct M v (hW.trans hV)))
    (fun _ _ hW i s => (C.restrict_tensorAct M v (hW.trans hV) i _).trans
      (congrArg (C.tensorAct M v (i.trans (hW.trans hV)))
        (restrict_pullSection_smul (hW.trans hq) i r s)))
    (fun _ _ hW i s => (restrict_pullSection_smul (hW.trans hq) i r _).trans
      (congrArg (_ • ·) (C.restrict_tensorAct M v (hW.trans hV) i s)))
    (fun W hW U hU₀ hU t m =>
      ((congrArg (C.tensorAct M v (hW.trans hV)) (smul_tensorSection hU _ t m)).trans
        ((C.tensorAct_tensorSection M v _ hU hU₀ _ m).trans
          ((congrArg₂ (· + ·)
            ((congrArg (fun z => tensorSection hU z m)
              (C.act_const hU (hW.trans hq) r _ t)).trans (smul_tensorSection hU _ _ m).symm)
            (smul_tensorSection hU _ t _).symm).trans (smul_add _ _ _).symm))).trans
        (congrArg (_ • ·) (C.tensorAct_tensorSection M v _ hU hU₀ t m).symm))
    le_rfl s

lemma tensorAct_tensorAct (v w : vectorFields X U₀) {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (hU : U ≤ U₀) (t : Γ(P, V)) (m : DSections M U) :
    C.tensorAct M v hV (C.tensorAct M w hV (tensorSection h t m)) =
      (tensorSection h (C.act h (restrictVectorField hU v)
          (C.act h (restrictVectorField hU w) t)) m +
        tensorSection h (C.act h (restrictVectorField hU w) t)
          (vectorFieldSMul M (restrictVectorField hU v) m)) +
      (tensorSection h (C.act h (restrictVectorField hU v) t)
          (vectorFieldSMul M (restrictVectorField hU w) m) +
        tensorSection h t (vectorFieldSMul M (restrictVectorField hU v)
          (vectorFieldSMul M (restrictVectorField hU w) m))) :=
  (congrArg (C.tensorAct M v hV) (C.tensorAct_tensorSection M w hV h hU t m)).trans
    ((map_add (C.tensorAct M v hV) _ _).trans (congrArg₂ (· + ·)
      (C.tensorAct_tensorSection M v hV h hU _ m) (C.tensorAct_tensorSection M v hV h hU t _)))

lemma tensorSection_act_lie (v w : vectorFields X U₀) {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (t : Γ(P, V)) (m : DSections M U₀) :
    tensorSection h (C.act h ⁅v, w⁆ t) m =
      tensorSection h (C.act h v (C.act h w t)) m - tensorSection h (C.act h w (C.act h v t)) m :=
  (congrArg (fun z => tensorSection h z m) (C.act_lie h v w t)).trans
    (map_sub (AddMonoidHom.mk' (fun z => tensorSection h z m)
      fun z z' => add_tensorSection h z z' m) _ _)

lemma tensorSection_smul_lie (v w : vectorFields X U₀) {V : Z.left.Opens}
    (h : V ≤ p.left ⁻¹ᵁ U₀) (t : Γ(P, V)) (m : DSections M U₀) :
    tensorSection h t (vectorFieldSMul M ⁅v, w⁆ m) =
      tensorSection h t (vectorFieldSMul M v (vectorFieldSMul M w m)) -
        tensorSection h t (vectorFieldSMul M w (vectorFieldSMul M v m)) :=
  eq_sub_of_add_eq ((tensorSection_add h t (vectorFieldSMul M ⁅v, w⁆ m)
    (vectorFieldSMul M w (vectorFieldSMul M v m))).symm.trans
      (congrArg (tensorSection h t) (eq_sub_iff_add_eq.1 (vectorFieldSMul_lie (M := M) v w m))))

lemma tensorAct_lie_tensorSection (w : vectorFields X U₀) {V : Z.left.Opens}
    (hV : V ≤ p.left ⁻¹ᵁ U₀) {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (hU : U ≤ U₀)
    (t : Γ(P, V)) (m : DSections M U) :
    C.tensorAct M ⁅v, w⁆ hV (tensorSection h t m) =
      C.tensorAct M v hV (C.tensorAct M w hV (tensorSection h t m)) -
        C.tensorAct M w hV (C.tensorAct M v hV (tensorSection h t m)) :=
  have e : restrictVectorField hU ⁅v, w⁆ =
      ⁅restrictVectorField hU v, restrictVectorField hU w⁆ := restrictVectorField_lie hU v w
  ((C.tensorAct_tensorSection M ⁅v, w⁆ hV h hU t m).trans
    ((congrArg (fun x => tensorSection h (C.act h x t) m +
        tensorSection h t (vectorFieldSMul M x m)) e).trans (congrArg₂ (· + ·)
      (C.tensorSection_act_lie M (restrictVectorField hU v) (restrictVectorField hU w) h t m)
      (tensorSection_smul_lie M (restrictVectorField hU v) (restrictVectorField hU w) h t m)))).trans
    ((sub_add_sub_eq_cross
      (tensorSection h (C.act h (restrictVectorField hU v) (C.act h (restrictVectorField hU w) t)) m)
      (tensorSection h (C.act h (restrictVectorField hU w) (C.act h (restrictVectorField hU v) t)) m)
      _ _
      (tensorSection h (C.act h (restrictVectorField hU w) t)
        (vectorFieldSMul M (restrictVectorField hU v) m))
      (tensorSection h (C.act h (restrictVectorField hU v) t)
        (vectorFieldSMul M (restrictVectorField hU w) m))).trans (congrArg₂ (· - ·)
      (C.tensorAct_tensorAct M v w hV h hU t m) (C.tensorAct_tensorAct M w v hV h hU t m)).symm)

lemma tensorAct_lie (w : vectorFields X U₀) {V : Z.left.Opens} (hV : V ≤ p.left ⁻¹ᵁ U₀)
    (s : Γ(tensorSheaf p P M, V)) :
    C.tensorAct M ⁅v, w⁆ hV s =
      C.tensorAct M v hV (C.tensorAct M w hV s) - C.tensorAct M w hV (C.tensorAct M v hV s) :=
  tensorSheaf_hom_ext (G := tensorAb p P M) hV
    (a := fun _ hW => C.tensorAct M ⁅v, w⁆ (hW.trans hV))
    (b := fun _ hW => (C.tensorAct M v (hW.trans hV)).comp (C.tensorAct M w (hW.trans hV)) -
      (C.tensorAct M w (hW.trans hV)).comp (C.tensorAct M v (hW.trans hV)))
    (fun _ _ hW i s => C.restrict_tensorAct M _ (hW.trans hV) i s)
    (fun _ _ hW i s => (map_sub (restrictModuleSection (tensorSheaf p P M) i) _ _).trans
      (congrArg₂ (· - ·)
        ((C.restrict_tensorAct M v (hW.trans hV) i _).trans
          (congrArg (C.tensorAct M v _) (C.restrict_tensorAct M w (hW.trans hV) i s)))
        ((C.restrict_tensorAct M w (hW.trans hV) i _).trans
          (congrArg (C.tensorAct M w _) (C.restrict_tensorAct M v (hW.trans hV) i s)))))
    (fun W hW U hU₀ hU t m => C.tensorAct_lie_tensorSection M v w (hW.trans hV) hU hU₀ t m)
    le_rfl s

/-- The connection on `p^* M ⊗ P`, the sheafification of `U ↦ P ⊗ M`: a vector field acts by
`v (t ⊗ m) = v t ⊗ m + t ⊗ v m`.

See more: standard textbooks -/
def tensor : ConnectionAlong p q (tensorSheaf p P M) where
  isPullback := C.isPullback
  act h := AddMonoidHom.mk' (fun v => C.tensorAct M v h)
    fun v w => AddMonoidHom.ext (C.tensorAct_add M v w h)
  act_map h i v s := C.restrict_tensorAct M v h i s
  act_restrict hU h v s := C.tensorAct_restrict M v hU h s
  act_smul h a v s := C.tensorAct_smul M v a h s
  act_leibniz h a v s := C.tensorAct_leibniz M v a h s
  act_const h hW r v s := C.tensorAct_const M v h hW r s
  act_lie h v w s := C.tensorAct_lie M v w h s

/-- The map `p^* φ ⊗ P`. -/
abbrev tensorSheafMap (p : Z ⟶ X) (P : Z.left.Modules)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M') :
    tensorSheaf p P M ⟶ tensorSheaf p P M' :=
  (moduleBimodule p P).sheafTensor.map ((forgetAction X).map φ).val

lemma tensorSheafMap_tensorSection {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (φ : M ⟶ M') {V : Z.left.Opens} {U : X.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (t : Γ(P, V))
    (m : DSections M U) :
    ((tensorSheafMap p P φ).app V).hom (tensorSection h t m) =
      tensorSection h t ((φ.val.app (op U)).hom m) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app
    (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Z.left)
      ((PresheafOfModules.toPresheaf _).map
        ((moduleBimodule p P).tensorMap ((forgetAction X).map φ).val))) (op V))
    (pair M h t m)).symm.trans
    (congrArg ((toTensorSheaf p P M').app (op V))
      ((moduleBimodule p P).tensorMapApp_tmul (M := underlyingModule M)
        (M' := underlyingModule M') ((forgetAction X).map φ).val ⟨U, h⟩ t m))

/-- The map `p^* φ ⊗ P` commutes with the connections. -/
lemma tensorSheafMap_act {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (φ : M ⟶ M')
    {U : X.left.Opens} {V : Z.left.Opens} (h : V ≤ p.left ⁻¹ᵁ U) (v : vectorFields X U)
    (s : Γ(tensorSheaf p P M, V)) :
    ((tensorSheafMap p P φ).app V).hom ((C.tensor M).act h v s) =
      (C.tensor M').act h v (((tensorSheafMap p P φ).app V).hom s) :=
  tensorSheaf_hom_ext (G := tensorAb p P M') h
    (a := fun W hW => ((tensorSheafMap p P φ).app W).hom.comp (C.tensorAct M v (hW.trans h)))
    (b := fun W hW => (C.tensorAct M' v (hW.trans h)).comp ((tensorSheafMap p P φ).app W).hom)
    (fun _ _ hW i s => (ConcreteCategory.congr_hom
        ((tensorSheafMap p P φ).mapPresheaf.naturality (homOfLE i).op) _).symm.trans
      (congrArg _ (C.restrict_tensorAct M v (hW.trans h) i s)))
    (fun _ _ hW i s => (C.restrict_tensorAct M' v (hW.trans h) i _).trans
      (congrArg (C.tensorAct M' v _) (ConcreteCategory.congr_hom
        ((tensorSheafMap p P φ).mapPresheaf.naturality (homOfLE i).op) s).symm))
    (fun W hW U' hU' hU t m =>
      ((congrArg ((tensorSheafMap p P φ).app W).hom
          (C.tensorAct_tensorSection M v _ hU hU' t m)).trans
        ((map_add ((tensorSheafMap p P φ).app W).hom _ _).trans (congrArg₂ (· + ·)
          (tensorSheafMap_tensorSection φ hU _ m)
          ((tensorSheafMap_tensorSection φ hU t _).trans (congrArg (tensorSection hU t)
            ((φ.val.app (op U')).hom.map_smul (restrictVectorField hU' v).1 m)))))).trans
        ((congrArg (C.tensorAct M' v (hW.trans h)) (tensorSheafMap_tensorSection φ hU t m)).trans
          (C.tensorAct_tensorSection M' v _ hU hU' t _)).symm)
    le_rfl s

end ConnectionAlong

end ClassicalLanglands
