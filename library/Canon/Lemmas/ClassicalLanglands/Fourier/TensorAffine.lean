import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorHom

/-!
# The tensor product with a module relative to a morphism, on affine opens

For `p : Z ⟶ X` and quasi-coherent modules `M` on `X` and `P` on `Z`, the sheaf
`p⁻¹M ⊗_{p⁻¹O_X} P` is `p^* M ⊗ P`. In particular it is quasi-coherent, and over an affine open
`W` lying over an affine open `U` its sections are `P(W) ⊗_{O(U)} M(U)`.

## Main results

* `ClassicalLanglands.isIso_moduleTensorComparison`: the comparison with `p^* M ⊗ P`.
* `ClassicalLanglands.bijective_affinePair`: the sections on affine opens.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct

namespace ClassicalLanglands

variable {k : Type u} [CommRing k] {X Z : Over (Spec (CommRingCat.of k))} (p : Z ⟶ X)
  (M : X.left.Modules) (P : Z.left.Modules) {U : X.left.Opens} {W : Z.left.Opens}
  (h : W ≤ p.left ⁻¹ᵁ U)

/-- The sections of a module on `Z` over an open lying over `U` as a module over the functions
on `U`. -/
@[implicit_reducible]
def pulledModule : Module Γ(X.left, U) Γ(P, W) :=
  Module.compHom _ (p.left.appLE U W h).hom

/-- The class of `t ⊗ m` in the sheaf `p⁻¹M ⊗ P`. -/
def sheafPair (t : Γ(P, W)) : Γ(M, U) →+ Γ((moduleBimodule p P).sheafTensor.obj M.val, W) :=
  AddMonoidHom.mk'
    (fun m => Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
      ((moduleBimodule p P).tmul (M := M.val) ⟨U, h⟩ t m))
    fun m n => (congrArg _ ((moduleBimodule p P).tmul_add (M := M.val) ⟨U, h⟩ t m n)).trans
      (map_add _ _ _)

/-- The class of `t ⊗ m` is balanced. -/
theorem sheafPair_smul (r : Γ(X.left, U)) (t : Γ(P, W)) (m : Γ(M, U)) :
    sheafPair p M P h (p.left.appLE U W h r • t) m = sheafPair p M P h t (r • m) :=
  congrArg (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W)
    ((moduleBimodule p P).act_tmul (M := M.val) ⟨U, h⟩ r t m)

/-- The sheaf `p⁻¹M ⊗ P`. -/
abbrev relativeTensor : Z.left.Modules :=
  (moduleBimodule p P).sheafTensor.obj M.val

/-- The pure tensor of the pullback of a section with a section. -/
def comparisonPair (W : Z.left.Opens) (V : X.left.Opens) (hV : W ≤ p.left ⁻¹ᵁ V) :
    Γ(P, W) →+ Γ(M, V) →+
      Γ(Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P, W) :=
  AddMonoidHom.mk'
    (fun t => AddMonoidHom.mk'
      (fun m => Scheme.Modules.tensorProductSection _ P W
        (Scheme.Modules.pullbackSectionHom p.left M hV m ⊗ₜ t))
      fun m n => (congrArg (fun x => Scheme.Modules.tensorProductSection _ P W (x ⊗ₜ t))
        (map_add (Scheme.Modules.pullbackSectionHom p.left M hV) m n)).trans
          ((congrArg (Scheme.Modules.tensorProductSection _ P W) (add_tmul _ _ t)).trans
            (map_add _ _ _)))
    fun t t' => AddMonoidHom.ext fun m =>
      (congrArg (Scheme.Modules.tensorProductSection _ P W)
        (tmul_add (Scheme.Modules.pullbackSectionHom p.left M hV m) t t')).trans (map_add _ _ _)

/-- The pure tensors are linear over the functions on `Z`. -/
theorem comparisonPair_smul (W : Z.left.Opens) (V : X.left.Opens) (hV : W ≤ p.left ⁻¹ᵁ V)
    (a : Γ(Z.left, W)) (t : Γ(P, W)) (m : Γ(M, V)) :
    comparisonPair p M P W V hV (a • t) m = a • comparisonPair p M P W V hV t m :=
  (congrArg (Scheme.Modules.tensorProductSection _ P W)
    (tmul_smul a (Scheme.Modules.pullbackSectionHom p.left M hV m) t)).trans
      (Scheme.Modules.tensorProductSection_smul _ P W a _)

/-- The pure tensors are balanced over the functions on `X`. -/
theorem comparisonPair_balanced (W : Z.left.Opens) (V : X.left.Opens) (hV : W ≤ p.left ⁻¹ᵁ V)
    (r : Γ(X.left, V)) (t : Γ(P, W)) (m : Γ(M, V)) :
    comparisonPair p M P W V hV (p.left.appLE V W hV r • t) m =
      comparisonPair p M P W V hV t (r • m) :=
  congrArg (Scheme.Modules.tensorProductSection _ P W)
    (((tmul_smul (p.left.appLE V W hV r) (Scheme.Modules.pullbackSectionHom p.left M hV m) t).trans
      (smul_tmul' _ _ _)).trans
        (congrArg (· ⊗ₜ t) (Scheme.Modules.pullbackSection_smul M hV r m).symm))

/-- The comparison with `p^* M ⊗ P` on one open, before sheafifying. -/
def tensorComparisonApp (W : Z.left.Opens) :
    (moduleBimodule p P).TensorObj M.val W →ₗ[Z.left.ringCatSheaf.obj.obj (op W)]
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P).val.obj (op W) :=
  (moduleBimodule p P).lift (RingHom.id _) (fun V => comparisonPair p M P W V.1 V.2)
    (fun V a t m => comparisonPair_smul p M P W V.1 V.2 a t m)
    (fun V r t m => comparisonPair_balanced p M P W V.1 V.2 r t m)
    fun _ V' j t m => congrArg (fun x => Scheme.Modules.tensorProductSection _ P W (x ⊗ₜ t))
      (Scheme.Modules.pullbackSection_res M V'.2 j.le m).symm

/-- The comparison on pairs. -/
theorem tensorComparisonApp_tmul (V : RelativeBimodule.Nhds p.left.base W) (t : Γ(P, W))
    (m : Γ(M, V.1)) :
    tensorComparisonApp p M P W ((moduleBimodule p P).tmul (M := M.val) V t m) =
      Scheme.Modules.tensorProductSection ((Scheme.Modules.pullback p.left).obj M) P W
        (Scheme.Modules.pullbackSectionHom p.left M V.2 m ⊗ₜ t) :=
  (moduleBimodule p P).lift_tmul _ _ _ _ _ V t m

/-- The comparison as a map of presheaves. -/
def tensorComparisonPresheaf :
    (moduleBimodule p P).tensorObj M.val ⟶
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P).val :=
  PresheafOfModules.homMk
    { app := fun W => AddCommGrpCat.ofHom (tensorComparisonApp p M P W.unop).toAddMonoidHom
      naturality := fun W W' i => AddCommGrpCat.hom_ext <|
        (moduleBimodule p P).tensor_ext (M := M.val) fun V t m => by
          refine (congrArg (tensorComparisonApp p M P W'.unop)
            ((moduleBimodule p P).restrict_tmul (M := M.val) i.unop V t m)).trans ?_
          refine (tensorComparisonApp_tmul p M P (RelativeBimodule.nhdsMap i.unop V) _ m).trans ?_
          refine Eq.trans ?_ (congrArg ((Scheme.Modules.tensorObj
            ((Scheme.Modules.pullback p.left).obj M) P).res i.unop.le)
              (tensorComparisonApp_tmul p M P V t m)).symm
          refine Eq.trans ?_ (Scheme.Modules.res_tensorProductSection_tmul _ P i.unop.le _ _).symm
          exact congrArg (fun x => Scheme.Modules.tensorProductSection _ P _ (x ⊗ₜ _))
            (Scheme.Modules.res_pullbackSection M V.2 i.unop.le m).symm }
    fun W s x => (tensorComparisonApp p M P W.unop).map_smul s x

/-- The comparison `p⁻¹M ⊗ P ⟶ p^* M ⊗ P`. -/
def moduleTensorComparison : relativeTensor p M P ⟶
    Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P :=
  ((PresheafOfModules.sheafificationAdjunction (𝟙 Z.left.ringCatSheaf.obj)).homEquiv
      ((moduleBimodule p P).tensorObj M.val)
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P)).symm
    (tensorComparisonPresheaf p M P)

/-- The comparison on sections of the presheaf. -/
theorem moduleTensorComparison_sheafificationSection (W : Z.left.Opens)
    (z : (moduleBimodule p P).TensorObj M.val W) :
    (moduleTensorComparison p M P).app W
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W z) =
      tensorComparisonApp p M P W z := by
  have h := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 Z.left.ringCatSheaf.obj)).homEquiv ((moduleBimodule p P).tensorObj M.val)
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P)).apply_symm_apply
        (tensorComparisonPresheaf p M P)
  have h' := ((PresheafOfModules.sheafificationAdjunction
    (𝟙 Z.left.ringCatSheaf.obj)).homEquiv_unit ((moduleBimodule p P).tensorObj M.val)
      (Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P) _).symm.trans h
  exact congr(($h').app (op W) z)

variable [M.IsQuasicoherent] [P.IsQuasicoherent]

/-- The pairing of sections on affine opens, in `p^* M ⊗ P`. -/
def affineComparison :
    letI := pulledModule p P h
    Γ(P, W) ⊗[Γ(X.left, U)] Γ(M, U) →+
      Γ(Scheme.Modules.tensorObj ((Scheme.Modules.pullback p.left).obj M) P, W) :=
  letI := pulledModule p P h
  liftAddHom (comparisonPair p M P W U h) fun r t m => comparisonPair_balanced p M P W U h r t m

/-- The pairing of sections on affine opens, in the presheaf. -/
def presheafPairing :
    letI := pulledModule p P h
    Γ(P, W) ⊗[Γ(X.left, U)] Γ(M, U) →+ (moduleBimodule p P).TensorObj M.val W :=
  letI := pulledModule p P h
  liftAddHom
    (AddMonoidHom.mk'
      (fun t => AddMonoidHom.mk' (fun m => (moduleBimodule p P).tmul (M := M.val) ⟨U, h⟩ t m)
        fun m n => (moduleBimodule p P).tmul_add (M := M.val) ⟨U, h⟩ t m n)
      fun t t' => AddMonoidHom.ext fun m =>
        (moduleBimodule p P).add_tmul (M := M.val) ⟨U, h⟩ t t' m)
    fun r t m => (moduleBimodule p P).act_tmul (M := M.val) ⟨U, h⟩ r t m

omit [M.IsQuasicoherent] [P.IsQuasicoherent] in
/-- The comparison of the pairing in the presheaf is the pairing. -/
theorem moduleTensorComparison_presheafPairing (x : letI := pulledModule p P h
    Γ(P, W) ⊗[Γ(X.left, U)] Γ(M, U)) :
    (moduleTensorComparison p M P).app W
        (Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
          (presheafPairing p M P h x)) = affineComparison p M P h x := by
  let := pulledModule p P h
  refine (moduleTensorComparison_sheafificationSection p M P W _).trans ?_
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]; rfl
  | tmul t m => exact tensorComparisonApp_tmul p M P ⟨U, h⟩ t m
  | add a b ha hb =>
    rw [map_add (presheafPairing p M P h), map_add (affineComparison p M P h)]
    exact (map_add (tensorComparisonApp p M P W) _ _).trans (congrArg₂ (· + ·) ha hb)

omit [M.IsQuasicoherent] [P.IsQuasicoherent] in
/-- A section of the presheaf is, over small opens, a sum of pairs over one open of `X`. -/
theorem exists_presheafPairing_eq {V : Z.left.Opens} (z : (moduleBimodule p P).TensorObj M.val V)
    (x : Z.left) (hx : x ∈ V) :
    ∃ O : X.left.Opens, p.left x ∈ O ∧ ∀ (U : X.left.Opens) (_ : U ≤ O) (W : Z.left.Opens)
      (hWV : W ≤ V) (hWU : W ≤ p.left ⁻¹ᵁ U),
        ∃ a, presheafPairing p M P hWU a = (moduleBimodule p P).restrict (homOfLE hWV) z := by
  let S : AddSubgroup ((moduleBimodule p P).TensorObj M.val V) :=
    { carrier := {z | ∃ O : X.left.Opens, p.left x ∈ O ∧ ∀ (U : X.left.Opens) (_ : U ≤ O)
        (W : Z.left.Opens) (hWV : W ≤ V) (hWU : W ≤ p.left ⁻¹ᵁ U),
          ∃ a, presheafPairing p M P hWU a = (moduleBimodule p P).restrict (homOfLE hWV) z}
      zero_mem' := ⟨⊤, trivial, fun U _ W hWV hWU =>
        ⟨0, (map_zero _).trans (map_zero _).symm⟩⟩
      add_mem' := by
        rintro a b ⟨O, hO, ha⟩ ⟨O', hO', hb⟩
        refine ⟨O ⊓ O', ⟨hO, hO'⟩, fun U hU W hWV hWU => ?_⟩
        obtain ⟨a', ha'⟩ := ha U (hU.trans inf_le_left) W hWV hWU
        obtain ⟨b', hb'⟩ := hb U (hU.trans inf_le_right) W hWV hWU
        exact ⟨a' + b', (map_add _ _ _).trans ((congrArg₂ (· + ·) ha' hb').trans
          (map_add _ _ _).symm)⟩
      neg_mem' := by
        rintro a ⟨O, hO, ha⟩
        refine ⟨O, hO, fun U hU W hWV hWU => ?_⟩
        obtain ⟨a', ha'⟩ := ha U hU W hWV hWU
        exact ⟨-a', (map_neg _ _).trans ((congrArg Neg.neg ha').trans (map_neg _ _).symm)⟩ }
  have hS : (QuotientAddGroup.mk' S : (moduleBimodule p P).TensorObj M.val V →+ _) = 0 :=
    (moduleBimodule p P).tensor_ext (M := M.val) fun N t m =>
      (QuotientAddGroup.eq_zero_iff _).2 ⟨N.1, N.2 hx, fun U hU W hWV hWU => by
        let := pulledModule p P hWU
        refine ⟨(P.res hWV t) ⊗ₜ (M.res hU m), ?_⟩
        refine ((moduleBimodule p P).tmul_map (M := M.val)
          (RelativeBimodule.nhdsMap (homOfLE hWV) N) (V' := ⟨U, hWU⟩) (homOfLE hU) _ m).trans ?_
        exact ((moduleBimodule p P).restrict_tmul (M := M.val) (homOfLE hWV) N t m).symm⟩
  exact (QuotientAddGroup.eq_zero_iff z).1 (DFunLike.congr_fun hS z)

/-- The pairing on affine opens is bijective. -/
theorem bijective_affineComparison (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    Function.Bijective (affineComparison p M P h) := by
  let := pulledModule p P h
  let φ := (p.left.appLE U W h).hom
  let : Algebra Γ(X.left, U) Γ(Z.left, W) := φ.toAlgebra
  let P' := (Scheme.Modules.pullback p.left).obj M
  let : Module Γ(X.left, U) Γ(P', W) := Module.compHom _ φ
  have : IsScalarTower Γ(X.left, U) Γ(Z.left, W) Γ(P', W) := .of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower Γ(X.left, U) Γ(Z.left, W) Γ(P, W) := .of_algebraMap_smul fun _ _ => rfl
  have : P'.IsQuasicoherent := Scheme.Modules.isQuasicoherent_pullback_obj p.left M
  let u : Γ(M, U) →ₗ[Γ(X.left, U)] Γ(P', W) :=
    { Scheme.Modules.pullbackSectionHom p.left M h with
      map_smul' := fun r m => Scheme.Modules.pullbackSection_smul M h r m }
  have hb : IsBaseChange Γ(Z.left, W) u :=
    (Scheme.Modules.isBaseChangeMap_pullbackSection p.left M hU hW h).isBaseChange
      (φ := φ) rfl u fun _ => rfl
  let e := ((TensorProduct.AlgebraTensorModule.cancelBaseChange Γ(X.left, U) Γ(Z.left, W)
      Γ(Z.left, W) Γ(P, W) Γ(M, U)).symm.toAddEquiv.trans
    (TensorProduct.congr (LinearEquiv.refl Γ(Z.left, W) Γ(P, W)) hb.equiv).toAddEquiv).trans
    (TensorProduct.comm Γ(Z.left, W) Γ(P, W) Γ(P', W)).toAddEquiv
  have he : affineComparison p M P h =
      (Scheme.Modules.tensorProductSection P' P W).comp e.toAddMonoidHom := by
    refine AddMonoidHom.ext fun z => ?_
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | tmul t m =>
      change _ = Scheme.Modules.tensorProductSection P' P W
        (TensorProduct.comm _ _ _ (TensorProduct.congr _ hb.equiv
          ((TensorProduct.AlgebraTensorModule.cancelBaseChange _ _ _ _ _).symm (t ⊗ₜ m))))
      rw [TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul, TensorProduct.congr_tmul,
        TensorProduct.comm_tmul, hb.equiv_tmul, one_smul]
      rfl
  rw [he]
  exact (Scheme.Modules.bijective_tensorProductSection P' P hW).comp e.bijective

/-- `p⁻¹M ⊗ P` is `p^* M ⊗ P`. -/
theorem isIso_moduleTensorComparison : IsIso (moduleTensorComparison p M P) := by
  let S := (moduleBimodule p P).tensorObj M.val
  let ψ := moduleTensorComparison p M P
  have hbasis : ∀ (z : Z.left) (O : Z.left.Opens), z ∈ O → ∃ V : Z.left.Opens,
      (IsAffineOpen V ∧ ∃ U : X.left.Opens, IsAffineOpen U ∧ V ≤ p.left ⁻¹ᵁ U) ∧
        z ∈ V ∧ V ≤ O := by
    intro z O hz
    obtain ⟨U, hU, hzU, -⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
      (U := ⊤) (x := p.left z) trivial
    obtain ⟨V, hV, hzV, hle⟩ := Opens.isBasis_iff_nbhd.1 Z.left.isBasis_affineOpens
      (U := O ⊓ p.left ⁻¹ᵁ U) (x := z) ⟨hz, hzU⟩
    exact ⟨V, ⟨hV, U, hU, hle.trans inf_le_right⟩, hzV, hle.trans inf_le_left⟩
  refine Scheme.Modules.isIso_of_bijective_app_affine ψ
    (fun V => IsAffineOpen V ∧ ∃ U : X.left.Opens, IsAffineOpen U ∧ V ≤ p.left ⁻¹ᵁ U) hbasis ?_
  rintro V ⟨hV, U, hU, hVU⟩
  refine ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_, fun y => ?_⟩
  · have hmem := Presheaf.imageSieve_mem (Opens.grothendieckTopology Z.left)
      (CategoryTheory.toSheafify (Opens.grothendieckTopology Z.left) S.presheaf) (U := op V) s
    have hloc : ∀ x : V, ∃ (W : Z.left.Opens) (hW : W ≤ V), x.1 ∈ W ∧
        (relativeTensor p M P).res hW s = 0 := by
      intro x
      obtain ⟨V', i, ⟨z, hz⟩, hxV'⟩ := hmem x.1 x.2
      obtain ⟨O, hO, hp⟩ := exists_presheafPairing_eq p M P z x.1 hxV'
      obtain ⟨U₀, hU₀, hxU₀, hle⟩ :=
        Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens (U := O) (x := p.left x.1) hO
      obtain ⟨W, hW, hxW, hWle⟩ := Opens.isBasis_iff_nbhd.1 Z.left.isBasis_affineOpens
        (U := V' ⊓ p.left ⁻¹ᵁ U₀) (x := x.1) ⟨hxV', hxU₀⟩
      refine ⟨W, (hWle.trans inf_le_left).trans i.le, hxW, ?_⟩
      obtain ⟨a, ha⟩ := hp U₀ hle W (hWle.trans inf_le_left) (hWle.trans inf_le_right)
      have e : Scheme.Modules.sheafificationSection S W
          (presheafPairing p M P (hWle.trans inf_le_right) a) =
            (relativeTensor p M P).res ((hWle.trans inf_le_left).trans i.le) s := by
        rw [ha]
        refine (Scheme.Modules.res_sheafificationSection S (hWle.trans inf_le_left) z).symm.trans ?_
        exact (congrArg ((relativeTensor p M P).res (hWle.trans inf_le_left)) hz).trans
          (Scheme.Modules.res_res i.le (hWle.trans inf_le_left) s)
      have h0 : affineComparison p M P (hWle.trans inf_le_right) a = 0 := by
        refine (moduleTensorComparison_presheafPairing p M P _ a).symm.trans
          ((congrArg (ψ.app W) e).trans ?_)
        refine (NatTrans.naturality_apply ψ.mapPresheaf
          (homOfLE ((hWle.trans inf_le_left).trans i.le)).op s).trans ?_
        exact (congrArg (fun y => Scheme.Modules.res _ ((hWle.trans inf_le_left).trans i.le) y)
          hs).trans (map_zero _)
      rw [← e, (bijective_affineComparison p M P _ hU₀ hW).1 (h0.trans (map_zero _).symm)]
      exact (congrArg _ (map_zero (presheafPairing p M P _))).trans (map_zero _)
    choose W hW hxW he using hloc
    exact TopCat.Sheaf.eq_of_locally_eq' ⟨_, (relativeTensor p M P).isSheaf⟩ W V
      (fun x => homOfLE (hW x)) (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩) s 0
      fun x => (he x).trans (map_zero _).symm
  · obtain ⟨a, rfl⟩ := (bijective_affineComparison p M P hVU hU hV).2 y
    exact ⟨_, moduleTensorComparison_presheafPairing p M P hVU a⟩

/-- On affine opens the sections of `p⁻¹M ⊗ P` are `P(W) ⊗ M(U)`. -/
theorem bijective_affinePair (hU : IsAffineOpen U) (hW : IsAffineOpen W) :
    letI := pulledModule p P h
    Function.Bijective fun a : Γ(P, W) ⊗[Γ(X.left, U)] Γ(M, U) =>
      Scheme.Modules.sheafificationSection ((moduleBimodule p P).tensorObj M.val) W
        (presheafPairing p M P h a) := by
  have := isIso_moduleTensorComparison p M P
  refine (Function.Bijective.of_comp_iff'
    (ConcreteCategory.bijective_of_isIso ((moduleTensorComparison p M P).app W)) _).1 ?_
  convert bijective_affineComparison p M P h hU hW using 1
  exact funext (moduleTensorComparison_presheafPairing p M P h)

/-- `p⁻¹M ⊗ P` is quasi-coherent. -/
theorem isQuasicoherent_relativeTensor : (relativeTensor p M P).IsQuasicoherent :=
  haveI := isIso_moduleTensorComparison p M P
  haveI := Scheme.Modules.isQuasicoherent_pullback_obj p.left M
  haveI := Scheme.Modules.isQuasicoherent_tensorObj ((Scheme.Modules.pullback p.left).obj M) P
  Scheme.Modules.isQuasicoherent_of_iso (asIso (moduleTensorComparison p M P)).symm

end ClassicalLanglands

end
